# Romain Kocupyr <rkocupyr@gmail.com> | Apache-2.0
"""Exact tests for embedding-to-sifting on the three-term branch."""
from fractions import Fraction as Q
from math import comb
from random import Random
r=Random(3142026)
def orbit():
    for d in range(17,49):
        a,b=2**d,3**d
        assert a*a>=100*b
        rows=[(comb(d,j)*2**j,2**(d-j)) for j in range(d+1)]
        assert sum(w for w,x in rows)==b
        for p in range(2*d,2*d+16,2):
            q=2*p
            T=sum(w*(b*x-a*a)**p for w,x in rows)
            assert T>=a*(a*a-b)**p
            assert 5**p*T>=b*(4*a*a)**p
            H=sum(w*(b*x)**q for w,x in rows)
            assert H>=comb(q,p)*T*(a*a)**p
            penalty=sum(w*(b*x)**q for w,x in rows if 5*b*x<6*a*a)
            assert H-100*penalty>=b*(a*a)**q
            assert comb(q,p)*(Q(4,5)**p)>=Q(101,100)**q*(2+100*Q(6,5)**q)
            assert Q(a*a,2*b*b)**p<=1
    print('256 orbit tests above m=100')
def cyc():
    for i in range(256):
        M=r.randrange(15,46,2)
        G=range(M)
        w=r.randrange(1,(M-1)//2+1)
        s=lambda j: min(j%M,(-j)%M)
        B={j for j in G if s(j)<=w}
        narrow=r.randrange(1,w+1)
        v=r.randrange(narrow+1)
        B2={j for j in G if s(j)<=narrow}
        B3={j for j in G if s(j)<=v}
        S=set()
        c=r.randrange(M)
        for t in r.sample(list(B),len(B)):
            if all((2*t-x)%M not in S and (2*x-t)%M not in S and (t+x)*((M+1)//2)%M not in S for x in S):S.add(t)
        A0={(x+c)%M for x in S}
        densities=[[Q(sum((x+j)%M in A0 for j in T),len(T)) for T in (B,B2)] for x in G]
        cap=max(max(v) for v in densities)
        dsum=sum(sum(v) for v in densities)/M
        assert any(min(v)>=dsum-cap for v in densities)
        A=B&S
        a,b=len(A),len(B)
        D={2*j%M for j in S&B2}
        E={2*j%M for j in B3}
        C={2*j%M for j in G if s(j)<=narrow+v}
        assert all((j+e)%M in C for j in D for e in E)
        assert sum((x-y)%M in D for x in C for y in E)==len(D)*len(E)
        g=lambda j: b*(j%M in A)-a*(j%M in B)
        H=[sum(g(z)*g(z+t) for z in G) for t in G]
        F=[sum(g(z)*g(t-z) for z in G) for t in G]
        raw=[sum((z+t)%M in A for z in A) for t in G]
        for t in G:
            loss=sum((z+t)%M not in B for z in B)
            if t in D:assert F[t]<=b*b-b*a*a+2*a*b*loss
            assert abs(H[t]+b*a*a-b*b*raw[t])<=2*a*b*loss+a*a*loss
        p=2*(1+i%6)
        U={x:[g(x+z) for z in G] for x in C}
        V={x:[g(-x-z) for z in G] for x in E}
        def gram(X,Y,R):
            val=0
            for x in X:
                for y in Y:
                    v=sum(a*b for a,b in zip(X[x],Y[y]))
                    assert v==R[(x-y)%M]
                    val+=v**p
            return Q(val,len(X)*len(Y))
        assert gram(U,V,F)<=max(gram(U,U,H),gram(V,V,H))
        for W in (C,E):
            Z={(j-x)%M for j in B for x in W}
            assert all(sum((x+z)%M in A and (y+z)%M in A for z in Z)==raw[(x-y)%M] for x in W for y in W)
    print('256 cyclic instances, both Gram orientations, overlap, boundary and transfer')
def weighted():
    for i in range(256):
        n=r.randint(2,9); m=r.randint(1,8)
        B=[{j for j in range(m) if r.randrange(2)} for x in range(n)]
        B[0]=set(range(m))
        H=[[len(a&b) for b in B] for a in B]
        q=100
        t=Q(2*m,5)
        p=16
        surplus=sum(v**p for row in H for v in row)-q*t**p*n*n
        assert surplus>0
        def pot(C,p):
            return sum((1-q*(H[x][y]<t))*H[x][y]**p for x in C for y in C)
        C=list(range(n))
        assert surplus<=pot(C,p)
        for k in range(p-1,-1,-1):
            C=max(([x for x in C if j in B[x]] for j in range(m)),key=lambda U:pot(U,k))
        assert q*sum(H[x][y]<t for x in C for y in C)<len(C)**2
        assert surplus<=m**p*len(C)**2
    print('256 positive extraction tests')
if __name__=='__main__':cyc();orbit();weighted()
def lift():
    for i in range(256):
        M=2*i+1
        G=range(M)
        I=(M+1)//2
        S=set(r.sample(range(M*10),r.randint(1,8)))
        S1={a* M+(a*I)%M for a in S}
        assert len(S1)==len(S)
        metric=lambda a,x:min((a*x)%M,(-a*x)%M)
        R=Q(r.randrange(10),20)
        h=Q(r.randrange(1,100),10000*(len(S)+1))
        for w in (R,(1-h)*R,(1+h)*R,(1+h/2)*R):
            B=lambda T:{x for x in G if all(metric(a,x)<=M*w for a in T)}
            assert {2*x%M for x in B(S)}==B(S1)
    print('256 odd modulus rank-preserving lifts of all four scales')
if __name__=='__main__':lift()
def centres():
    for _ in range(256):
        M=r.randrange(1,90,2)
        G=range(M)
        A={x for x in G if r.randrange(3)}
        c=r.choice(G)
        w=r.randrange(M)
        h=r.randint(0,w)
        ball=lambda n:{x for x in G if min(x,M-x)<=n}
        W,R=ball(w),ball(w-h)
        U,V=ball(r.randint(0,h)),ball(r.randint(0,h))
        cut=lambda A,B,x:{z for z in B if (z+x)%M in A}
        den=lambda A,B,x:Q(len(cut(A,B,x)),len(B)) if B else Q(0)
        a=den(A,W,c)
        e=1-Q(len(R),len(W))
        assert a-e<=Q(len(cut(A,R,c)),len(W))
        assert all({(z-y)%M for z in cut(A,R,c)}<=W for y in U|V)
        for B in (U,V):
            assert sum(den(A,B,t+c) for t in W)>=len(W)*(a-e)
        cap=max(max(den(A,B,t+c) for B in (U,V)) for t in W)
        assert any(min(den(A,B,t+c) for B in (U,V))>=2*(a-e)-cap for t in W)
        for B in (U,set()):
            assert 0<=den(A,B,c)<=1
            assert den(A,B,c)*len(B)==len(cut(A,B,c))
            assert den(cut(A,G,c),B,0)==den(A,B,c)
            assert all(den(cut(cut(A,G,c),V,0),B,y)<=den(A,B,y+c) for y in G)
        X=set()
        for x in r.sample(list(G),M):
            if all((2*x-y)%M not in X and (2*y-x)%M not in X and (x+y)*((M+1)//2)%M not in X for y in X):
                X.add(x)
        Y=cut(X,G,c)
        assert all(x==y or (2*x-y)%M not in Y for x in Y for y in Y)
    print('256 tests of common centre selection via trimming and translation of the density')
if __name__=='__main__':centres()
def regular():
    from math import ceil
    for _ in range(256):
        M=r.randrange(1,151,2)
        S=set(r.sample(range(M*10),r.randint(0,8)))
        d=len(S)
        R=Q(r.randint(1,100),100)
        e=Q(r.randint(3,30),30)
        h=e/(100*(d+1))
        K=ceil(8*(d+1)/e)
        g=lambda i:R/2+2*i*h*R
        assert g(K)<=R
        t=[max((min(a*x%M,(-a*x)%M) for a in S),default=0) for x in range(M)]
        size=lambda w:sum(j<=(w*M).__floor__() for j in t)
        assert size(R)<=5**d*size(R/2)
        assert (1+e)**K>5**d
        assert (1+e)*(1-e/2)>=1
        found=False
        for i in range(K):
            w=g(i)+h*R
            assert g(i)<=(1-h)*w<=(1+h)*w<=g(i+1)
            if not found and size((1+h)*w)<=(1+e)*size((1-h)*w):
                found=True
        assert found
    print('256 tests of the shifted regular-radius grid using one doubling estimate')
if __name__=='__main__':regular()
