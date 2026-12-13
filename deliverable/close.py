# Romain Kocupyr <rkocupyr@gmail.com> | Apache-2.0
"""Stress-test the implications in the closing argument. No finite test proves a limit."""
from decimal import Decimal as D, localcontext
from random import Random
from fractions import Fraction as F

def check(seed):
    g=Random(seed)
    with localcontext() as ctx:
        ctx.prec=70
        t=D(g.randint(1,100000))/500
        j=g.randrange(0,20000)
        L=t+D(j)/200+D(seed)/100
        U=1+L
        d=int(D(j)*10**23*U**6)
        assert d<=10**26*U**7
        assert d+int(10**22*U**6)+1<=(j+1)*10**23*U**6
        loss=[D(g.randrange(10**6))/10**6*160*U for _ in range(6)]
        assert D(j)*1000*U+sum(loss)<(j+1)*1000*U
        a=(-t).exp()
        assert a>=(-L).exp()
        assert D('1.16')*D('0.98')*a>D('1.01')*a>(D(1)/200-t).exp()
        assert D('1.01')*a>1 or t>=D(1)/200
        assert (-L).exp()/1000<=a
        # model of height descent with integral local count and random excess
        T=F(g.randrange(1,100000),100)
        step=F(100+g.randrange(1,100),20000)
        n=T//step
        assert T-n*step>=0 and T-(n+1)*step<0 and n<=200*T
        # Stress the conversion log N <= 10^40(1+L)^9 to an epsilon bound.
        # If density >= eps / log N then L <= log(3 log N/eps).
        eps=D(1)/D(seed+1)
        logN=D(10)**(100+seed)
        lcap=(3*logN/eps).ln()
        assert 10**40*(1+lcap)**9<logN
        # In a finite AP-free example the asserted step exits immediately.
        N=2+g.randrange(100)
        A=set()
        for x in range(1,N+1):
            if all(2*y-x not in A for y in A): A.add(x)
        assert all(x==z or (x+z)%2 or (x+z)//2 not in A for x in A for z in A)
        assert D(N).ln()<=10**40*(1+(D(2*N+1)/len(A)).ln())**9

if __name__=="__main__":
    for seed in range(1,385): check(seed)
    print("384 cases passed per family: rank, six log losses, density gain, descent, log implications, finite exit")

