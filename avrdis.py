#!/usr/bin/env python3
"""
avrdisasm.py - A disassembler for the classic AVR (ATmega/ATtiny) instruction set.

Reads an Intel HEX firmware image (as produced by any AVR programmer/dumper)
and converts the 16-bit program-memory words back into AVR assembly mnemonics.

Usage:
    python3 avrdisasm.py input.hex output.asm [-d]

    -d          also echo the listing to the terminal while writing it
    -h, --help  show this help text

Author: SYEED MOHD AMEEN                                    Dated: 28/11/2026                                  
webpage: https://syeedameen.github.io/  
License: GPLv3 
"""





# TODO: 
#       1. add output assembly file generating function)
#       2. build a test case of all the instrucitons and generate hex file
#       3. add some matrix about hex code like opcode (0x00 - 0xff) histogram, instruction by there occurance 
#          frequencies MOV A, R1 = 45


import sys


# Intel HEX reader (self-contained, no external dependency)
def read_intel_hex(path):
    """Return a dict {byte_address: byte_value} decoded from an Intel HEX file."""
    mem = {}
    base_ext = 0
    with open(path, "r") as f:
        for lineno, line in enumerate(f, 1):
            line = line.strip()
            if not line:
                continue
            if line[0] != ":":
                raise ValueError(f"line {lineno}: record does not start with ':'")
            data = bytes.fromhex(line[1:])
            byte_count = data[0]
            address = (data[1] << 8) | data[2]
            rec_type = data[3]
            payload = data[4:4 + byte_count]
            checksum = data[4 + byte_count]

            calc = (byte_count + (address >> 8) + (address & 0xFF) + rec_type +
                    sum(payload)) & 0xFF
            calc = (-calc) & 0xFF
            if calc != checksum:
                raise ValueError(f"line {lineno}: checksum mismatch "
                                  f"(got 0x{checksum:02X}, expected 0x{calc:02X})")

            if rec_type == 0x00:          # data
                full_addr = base_ext + address
                for i, b in enumerate(payload):
                    mem[full_addr + i] = b
            elif rec_type == 0x01:        # end of file
                break
            elif rec_type == 0x02:        # extended segment address
                base_ext = ((payload[0] << 8) | payload[1]) * 16
            elif rec_type == 0x04:        # extended linear address
                base_ext = ((payload[0] << 8) | payload[1]) << 16
            # 0x03 / 0x05 (start segment / start linear) carry no data we need
    return mem


def mem_to_words(mem):
    """Pack a byte-addressed memory dict into a word-addressed list: AVR
    program memory is organised as 16-bit words, stored little-endian."""
    if not mem:
        return []
    size = max(mem) + 1
    if size % 2:
        size += 1
    flat = bytearray(size)
    for addr, b in mem.items():
        flat[addr] = b
    return [flat[i] | (flat[i + 1] << 8) for i in range(0, size, 2)]



# Small helpers
def signed(value, bits):
    if value & (1 << (bits - 1)):
        value -= (1 << bits)
    return value


def rd5_rr5(word):
    """Standard two full-register op: ...dddd... with r split across bit 9 and bits 3-0."""
    d = (word >> 4) & 0x1F
    r = ((word >> 9) & 0x01) << 4 | (word & 0x0F)
    return d, r


def rd4_k8(word):
    """Immediate op restricted to R16-R31: oooo KKKK dddd KKKK."""
    d = 16 + ((word >> 4) & 0x0F)
    k = ((word >> 4) & 0xF0) | (word & 0x0F)
    return d, k


def d5(word):
    return (word >> 4) & 0x1F


BIT_NAMES = ["C", "Z", "N", "V", "S", "H", "T", "I"]
BRBS_ALIAS = ["BRCS", "BREQ", "BRMI", "BRVS", "BRLT", "BRHS", "BRTS", "BRIE"]
BRBC_ALIAS = ["BRCC", "BRNE", "BRPL", "BRVC", "BRGE", "BRHC", "BRTC", "BRID"]
BSET_ALIAS = ["SEC", "SEZ", "SEN", "SEV", "SES", "SEH", "SET", "SEI"]
BCLR_ALIAS = ["CLC", "CLZ", "CLN", "CLV", "CLS", "CLH", "CLT", "CLI"]



# The decoder: returns (mnemonic_text, word_count)
# pc is the CURRENT instruction's word address (for relative-branch targets)
def decode(words, pc):
    w = words[pc]
    w2 = words[pc + 1] if pc + 1 < len(words) else None

    def get(mask, value):
        return (w & mask) == value

    # fixed, zero-operand instructions 
    FIXED = {
        0x0000: "NOP", 0x9598: "BREAK", 0x9519: "EICALL", 0x9409: "IJMP",
        0x9419: "EIJMP", 0x9509: "ICALL", 0x9508: "RET", 0x9518: "RETI",
        0x95C8: "LPM", 0x95D8: "ELPM", 0x95E8: "SPM", 0x95F8: "SPM Z+",
        0x9588: "SLEEP", 0x95A8: "WDR",
    }
    if w in FIXED:
        return FIXED[w], 1

    # two-word (32-bit) instructions: JMP / CALL / LDS / STS 
    if get(0xFE0E, 0x940C) and w2 is not None:               # JMP k22 (word address)
        k = (((w >> 3) & 0x3E) | (w & 0x01)) << 16 | w2
        return f"JMP 0x{k * 2:06X}", 2
    if get(0xFE0E, 0x940E) and w2 is not None:               # CALL k22 (word address)
        k = (((w >> 3) & 0x3E) | (w & 0x01)) << 16 | w2
        return f"CALL 0x{k * 2:06X}", 2
    if get(0xFE0F, 0x9000) and w2 is not None:                # LDS Rd, k16
        d = d5(w)
        return f"LDS R{d}, 0x{w2:04X}", 2
    if get(0xFE0F, 0x9200) and w2 is not None:                # STS k16, Rr
        r = d5(w)
        return f"STS 0x{w2:04X}, R{r}", 2

    # relative jump / call 
    if get(0xF000, 0xC000):                                   # RJMP k
        k = signed(w & 0x0FFF, 12)
        return f"RJMP 0x{((pc + 1 + k) * 2) & 0xFFFFFF:06X}", 1
    if get(0xF000, 0xD000):                                   # RCALL k
        k = signed(w & 0x0FFF, 12)
        return f"RCALL 0x{((pc + 1 + k) * 2) & 0xFFFFFF:06X}", 1

    # conditional branches
    if get(0xFC00, 0xF000):                                   # BRBS s,k
        k = signed((w >> 3) & 0x7F, 7)
        s = w & 0x07
        return f"{BRBS_ALIAS[s]} 0x{((pc + 1 + k) * 2) & 0xFFFFFF:06X}", 1
    if get(0xFC00, 0xF400):                                   # BRBC s,k
        k = signed((w >> 3) & 0x7F, 7)
        s = w & 0x07
        return f"{BRBC_ALIAS[s]} 0x{((pc + 1 + k) * 2) & 0xFFFFFF:06X}", 1

    # bit-test skip instructions 
    if get(0xFE08, 0xFC00):                                    # SBRC Rr,b
        r = ((w >> 4) & 0x1F)
        b = w & 0x07
        return f"SBRC R{r}, {b}", 1
    if get(0xFE08, 0xFE00):                                    # SBRS Rr,b
        r = ((w >> 4) & 0x1F)
        b = w & 0x07
        return f"SBRS R{r}, {b}", 1
    if get(0xFE08, 0xF800):                                    # BLD Rd,b
        d = d5(w)
        b = w & 0x07
        return f"BLD R{d}, {b}", 1
    if get(0xFE08, 0xFA00):                                    # BST Rd,b
        d = d5(w)
        b = w & 0x07
        return f"BST R{d}, {b}", 1

    # I/O bit instructions 
    if get(0xFF00, 0x9800):                                    # CBI A,b
        a = (w >> 3) & 0x1F
        b = w & 0x07
        return f"CBI 0x{a:02X}, {b}", 1
    if get(0xFF00, 0x9A00):                                    # SBI A,b
        a = (w >> 3) & 0x1F
        b = w & 0x07
        return f"SBI 0x{a:02X}, {b}", 1
    if get(0xFF00, 0x9900):                                    # SBIC A,b
        a = (w >> 3) & 0x1F
        b = w & 0x07
        return f"SBIC 0x{a:02X}, {b}", 1
    if get(0xFF00, 0x9B00):                                    # SBIS A,b
        a = (w >> 3) & 0x1F
        b = w & 0x07
        return f"SBIS 0x{a:02X}, {b}", 1

    # IN / OUT 
    if get(0xF800, 0xB000):                                    # IN Rd,A
        d = d5(w)
        a = ((w >> 9) & 0x03) << 4 | (w & 0x0F)
        return f"IN R{d}, 0x{a:02X}", 1
    if get(0xF800, 0xB800):                                    # OUT A,Rr
        r = d5(w)
        a = ((w >> 9) & 0x03) << 4 | (w & 0x0F)
        return f"OUT 0x{a:02X}, R{r}", 1

    # BSET / BCLR (and their SEx/CLx aliases) 
    if get(0xFF8F, 0x9408):
        s = (w >> 4) & 0x07
        return BSET_ALIAS[s], 1
    if get(0xFF8F, 0x9488):
        s = (w >> 4) & 0x07
        return BCLR_ALIAS[s], 1

    # ADIW / SBIW (register-pair immediate) 
    if get(0xFF00, 0x9600) or get(0xFF00, 0x9700):
        name = "ADIW" if get(0xFF00, 0x9600) else "SBIW"
        idx = (w >> 4) & 0x03
        reg = 24 + 2 * idx
        k = ((w >> 2) & 0x30) | (w & 0x0F)
        return f"{name} R{reg + 1}:R{reg}, 0x{k:02X}", 1

    # MOVW / MULS / MULSU / FMUL family 
    if get(0xFF00, 0x0100):                                    # MOVW
        d = ((w >> 4) & 0x0F) * 2
        r = (w & 0x0F) * 2
        return f"MOVW R{d}, R{r}", 1
    if get(0xFF00, 0x0200):                                    # MULS
        d = 16 + ((w >> 4) & 0x0F)
        r = 16 + (w & 0x0F)
        return f"MULS R{d}, R{r}", 1
    if get(0xFF88, 0x0300):
        d = 16 + ((w >> 4) & 0x07)
        r = 16 + (w & 0x07)
        return f"MULSU R{d}, R{r}", 1
    if get(0xFF88, 0x0308):
        d = 16 + ((w >> 4) & 0x07)
        r = 16 + (w & 0x07)
        return f"FMUL R{d}, R{r}", 1
    if get(0xFF88, 0x0380):
        d = 16 + ((w >> 4) & 0x07)
        r = 16 + (w & 0x07)
        return f"FMULS R{d}, R{r}", 1
    if get(0xFF88, 0x0388):
        d = 16 + ((w >> 4) & 0x07)
        r = 16 + (w & 0x07)
        return f"FMULSU R{d}, R{r}", 1

    # LD/LDD/ST/STD with Y or Z (+optional q displacement) 
    if get(0xD208, 0x8008) or get(0xD208, 0x8000) or \
       get(0xD208, 0x8208) or get(0xD208, 0x8200):
        d = d5(w)
        is_st = bool(w & 0x0200)
        is_y = bool(w & 0x0008)
        q = ((w >> 8) & 0x20) | ((w >> 7) & 0x18) | (w & 0x07)
        ptr = "Y" if is_y else "Z"
        if q == 0:
            return (f"ST {ptr}, R{d}" if is_st else f"LD R{d}, {ptr}"), 1
        return (f"STD {ptr}+{q}, R{d}" if is_st else f"LDD R{d}, {ptr}+{q}"), 1

    # LD/ST with X, X+, -X, Y+, -Y, Z+, -Z and PUSH/POP 
    if get(0xFE0F, 0x9004):
        return f"LPM R{d5(w)}, Z", 1
    if get(0xFE0F, 0x9005):
        return f"LPM R{d5(w)}, Z+", 1
    if get(0xFE0F, 0x9006):
        return f"ELPM R{d5(w)}, Z", 1
    if get(0xFE0F, 0x9007):
        return f"ELPM R{d5(w)}, Z+", 1
    if get(0xFE0F, 0x9001):
        return f"LD R{d5(w)}, Z+", 1
    if get(0xFE0F, 0x9002):
        return f"LD R{d5(w)}, -Z", 1
    if get(0xFE0F, 0x9009):
        return f"LD R{d5(w)}, Y+", 1
    if get(0xFE0F, 0x900A):
        return f"LD R{d5(w)}, -Y", 1
    if get(0xFE0F, 0x900C):
        return f"LD R{d5(w)}, X", 1
    if get(0xFE0F, 0x900D):
        return f"LD R{d5(w)}, X+", 1
    if get(0xFE0F, 0x900E):
        return f"LD R{d5(w)}, -X", 1
    if get(0xFE0F, 0x900F):
        return f"POP R{d5(w)}", 1
    if get(0xFE0F, 0x9201):
        return f"ST Z+, R{d5(w)}", 1
    if get(0xFE0F, 0x9202):
        return f"ST -Z, R{d5(w)}", 1
    if get(0xFE0F, 0x9209):
        return f"ST Y+, R{d5(w)}", 1
    if get(0xFE0F, 0x920A):
        return f"ST -Y, R{d5(w)}", 1
    if get(0xFE0F, 0x920C):
        return f"ST X, R{d5(w)}", 1
    if get(0xFE0F, 0x920D):
        return f"ST X+, R{d5(w)}", 1
    if get(0xFE0F, 0x920E):
        return f"ST -X, R{d5(w)}", 1
    if get(0xFE0F, 0x920F):
        return f"PUSH R{d5(w)}", 1

    # single-register ALU ops 
    SINGLE = {0x9400: "COM", 0x9401: "NEG", 0x9402: "SWAP", 0x9403: "INC",
              0x9405: "ASR", 0x9406: "LSR", 0x9407: "ROR", 0x940A: "DEC"}
    for val, name in SINGLE.items():
        if get(0xFE0F, val):
            return f"{name} R{d5(w)}", 1

    # SER (LDI Rd,0xFF alias) 
    if get(0xFF0F, 0xEF0F):
        d = 16 + ((w >> 4) & 0x0F)
        return f"SER R{d}", 1

    # immediate ops restricted to R16-R31 
    IMM = {0x3000: "CPI", 0x4000: "SBCI", 0x5000: "SUBI",
           0x6000: "ORI", 0x7000: "ANDI", 0xE000: "LDI"}
    for val, name in IMM.items():
        if get(0xF000, val):
            d, k = rd4_k8(w)
            return f"{name} R{d}, 0x{k:02X}", 1

    # two full-register ops 
    TWOREG = {0x1C00: "ADC", 0x0C00: "ADD", 0x2000: "AND", 0x1400: "CP",
              0x0400: "CPC", 0x1000: "CPSE", 0x2400: "EOR", 0x2C00: "MOV",
              0x9C00: "MUL", 0x2800: "OR", 0x0800: "SBC", 0x1800: "SUB"}
    for val, name in TWOREG.items():
        if get(0xFC00, val):
            d, r = rd5_rr5(w)
            if name == "ADD" and d == r:
                return f"LSL R{d}", 1
            if name == "ADC" and d == r:
                return f"ROL R{d}", 1
            if name == "AND" and d == r:
                return f"TST R{d}", 1
            if name == "EOR" and d == r:
                return f"CLR R{d}", 1
            return f"{name} R{d}, R{r}", 1

    # unrecognised opcode 
    return f".DW 0x{w:04X}  ; unknown/unsupported opcode", 1


# Main: read the hex file, walk the word array, write the listing
def main(argv):
    if len(argv) < 2 or argv[0] in ("-h", "--help", "-help"):
        print(__doc__)
        return 0

    input_file, output_file = argv[0], argv[1]
    dump = "-d" in argv[2:]

    mem = read_intel_hex(input_file)
    words = mem_to_words(mem)

    with open(output_file, "w") as fd:
        pc = 0
        while pc < len(words):
            mnem, length = decode(words, pc)
            if length == 1:
                opbytes = f"{words[pc]:04X}"
            else:
                opbytes = f"{words[pc]:04X} {words[pc + 1]:04X}"
            line = f"{pc * 2:04X}\t({opbytes})\t: {mnem}\n"
            fd.write(line)
            if dump:
                print(line, end="")
            pc += length

    print(f"Disassembly written to {output_file} ({len(words)} words processed).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
