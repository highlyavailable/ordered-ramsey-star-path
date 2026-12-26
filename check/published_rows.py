#!/usr/bin/env python3
"""Compares both formulas with the first rows (b = 3, 4, ...) of Tables 4, 7, 12 and 13 of arXiv:2604.16188v1."""
from math import isqrt
def k(x): return (1 + isqrt(4 * x)) // 2            # floor(1/2 + sqrt(x)) for integers x >= 0
alt = lambda b: b + k(b)                            # R(S_3, P_b^alt)  = R(P_3^alt, P_b^ralt)
ralt = lambda b: b + k(b - 1)                       # R(S_3, P_b^ralt) = R(P_3^alt, P_b^alt)
rows = {
    "Table 4,  P_3^alt vs P_b^alt ": (ralt, [4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27]),
    "Table 7,  P_3^alt vs P_b^ralt": (alt, [5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24]),
    "Table 12, S_3 vs P_b^alt     ": (alt, [5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19]),
    "Table 13, S_3 vs P_b^ralt    ": (ralt, [4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19]),
}
for name, (f, row) in rows.items():
    assert row == [f(b) for b in range(3, 3 + len(row))], name
    print(name, len(row), "values agree")
print("total", sum(len(r) for _, r in rows.values()))
