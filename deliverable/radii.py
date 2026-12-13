# Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
# SPDX-License-Identifier: Apache-2.0
"""Finite numerical checks in log-space with 80-digit precision."""
from decimal import Decimal as D, localcontext, ROUND_CEILING
from random import Random


def run():
    rng = Random(23176)
    with localcontext() as ctx:
        ctx.prec = 80
        assert 11**25 >= 10**26
        for i in range(320):
            L = D(i)/32 if i < 160 else D(rng.randrange(10**14))/100
            U = 1+L
            k = (10*U).to_integral_value(rounding=ROUND_CEILING)
            depth = (10**22*U**6).to_integral_value(rounding=ROUND_CEILING)
            assert 0 < k <= 11*U and 0 < depth <= 10**23*U**6
            S = int(10**26*U**7)
            log_loss = L+D(10**8*(S+1)).ln()
            assert log_loss <= 90*U
            for d in (1, k, depth):
                assert (D(200)*d).ln() <= 70*U
                assert log_loss + (D(200)*d).ln() <= 160*U
            j = int(200*L)
            neg_log_w = (j+1)*1000*U
            vol_loss = S*(neg_log_w+D(2).ln())
            assert vol_loss <= 10**32*U**9
            assert D(10**40)*U**9-vol_loss-2*L+2*D('0.98').ln() > D(100).ln()
    print('320 boundary tests for rank, depth, width, volume, mass; 960 shrink budgets')


if __name__ == '__main__':
    run()
