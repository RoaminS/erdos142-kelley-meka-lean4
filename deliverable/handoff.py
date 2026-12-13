# Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
# SPDX-License-Identifier: Apache-2.0
"""Exact finite tests of the CS / Chang window handoff."""
from fractions import Fraction as Q
from random import Random


def run():
    rng = Random(23177)
    for i in range(256):
        n = rng.randrange(3, 32)
        d = rng.randrange(2, 20)
        M = n*d
        S = {rng.randrange(1, n)*d for _ in range(3)}
        eps = Q(1, 10**6*rng.randrange(1, 10**6))
        thin = eps/(100*(len(S)+1))
        r = Q(2*rng.randrange(n)+1, 2*n)
        k = rng.randrange(10, 30)
        D = rng.randrange(10, 30)
        p = thin*r/(k*rng.randrange(100, 201))
        q = thin*p/(D*rng.randrange(100, 201))
        w = thin*q/(D*rng.randrange(100, 201))

        def ball(u):
            return {x for x in range(M) if all(min(a*x % M, -a*x % M) <= M*u for a in S)}
        for u in (r, p, q, w):
            assert len(ball((1+thin)*u)) <= (1+eps)*len(ball((1-thin)*u))
        W, Y = ball((1+thin/2)*r), ball((1+thin)*r)
        P, H, A = ball(p), ball((1+thin)*p), ball(q)
        assert len(Y) <= 2*len(ball(r))
        assert len(H) <= 2*len(P)
        assert len(P) > 1 and len(A) > 1
        assert all((x-t) % M in Y for x in W for t in P)
        assert (1+thin/2)*r+2*k*p <= (1+thin)*r
        assert p+D*q <= (1+thin)*p
        assert 0 < w <= q <= p <= r <= 1
        assert thin**3*r/(200**3*k*D**2) <= w
        V = {(a-b) % M for a in P for b in P}
        C = W
        for _ in range(k):
            C = {(x+v) % M for x in C for v in V}
            assert C <= Y
        C = P
        for _ in range(D):
            C = {(x-a) % M for x in C for a in A}
            assert C <= H
    print('256 exact regular cyclic windows, all prefix walks and shift coverings checked')


if __name__ == '__main__':
    run()
