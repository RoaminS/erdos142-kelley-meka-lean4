# Romain Kocupyr <rkocupyr@gmail.com> | Apache-2.0
"""Exact v2 window and ZMod ball comparison, including the duplicate centre at M."""
from fractions import Fraction
from random import Random

def run():
    r = Random(14207)
    for i in range(512):
        n = r.randrange(129)
        m = 2*n+1
        c = [0, m, r.randrange(m+1)][i % 3]
        S = {r.randrange(3*m+1) for _ in range(i % 7)}
        w = Fraction(r.randrange(-2, m+1), m+1)
        A = {x for x in range(1,n+1) if r.randrange(2)}
        J = range(1,m+1)
        W = {x for x in J if all(min(a*(x+m-c)%m,a*(c+m-x)%m)<=w*m for a in S)}
        B = {z for z in range(m) if all(min((a*z)%m,(-a*z)%m)<=w*m for a in S)}
        f = {x:(x-c)%m for x in J}
        assert set(f.values()) == set(range(m))
        assert {f[x] for x in W} == B and len(W) == len(B)
        cut = {z for z in B if (z+c)%m in A}
        assert {f[x] for x in W&A} == cut and len(W&A) == len(cut)
    print("512 exact window, centred ball, cut, residue and cardinality comparisons passed")
if __name__ == '__main__':
    run()
