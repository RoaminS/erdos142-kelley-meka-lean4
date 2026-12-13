# Romain Kocupyr <rkocupyr@gmail.com> | Apache-2.0
"""Independent, integer-only regression checks for the finite implications and saved witnesses."""
from itertools import combinations
from pathlib import Path
import json
from fractions import Fraction as Q

def feasible(N,k,V):
    if any(type(x)!=int or not 1<=x<=N for x in V) or len(set(V))!=len(V):
        return False
    bits=sum(1<<x for x in V)
    for d in range(1,(N-1)//(k-1)+1):
        m=bits
        for j in range(1,k):
            m&=bits>>(d*j)
        if m:return False
    return True

def cases():
    # Exhaustive small-set version including sets hitting sharp equality at the stop.
    for M in [3,5,7]:
        for mask in range(1,1<<M):
            A={i for i in range(M) if mask>>i&1}
            c=[sum((x+t)%M in A for x in A) for t in range(M)]
            for xm in range(1,1<<M):
                X={i for i in range(M) if xm>>i&1}
                E=sum(c[(x-y)%M] for x in X for y in X)
                assert E<=len(A)*len(X)**2
                m=Q(E,1001*len(X)**2)
                eta=m/M
                b={(x,y) for x in X for y in X if 5*c[(x-y)%M]<12*m}
                zset={(a-x)%M for x in X for a in A}
                cols=[{x for x in X if (x+z)%M in A} for z in zset]
                profit=[len(Y)**2-100*sum(x in Y and y in Y for x,y in b) for Y in cols]
                assert sum(profit)==E-100*sum(c[(x-y)%M] for x,y in b)
                assert max(profit)>=(eta*len(X))**2 and sum(profit)>760*m*len(X)**2
                yield M

def nested():
    # Genuine repeated iterations at the original beta: subgroup of order a in cyclic group a*d.
    for a in (101,173):
        for d in (999,1000,1001,1999,2000,2001,10**5,10**9):
            beta=Q(1,d)
            m=a*beta
            # X=F is a subgroup. Every nonempty column is X; c(x-y)=a throughout.
            i=0
            while a>1000*m:
                assert a>=Q(12,5)*m
                i+=1
                m*=2
            assert Q(6,5)*m<=a<=1000*m
            yield d,i

if __name__=="__main__":
    print("exhaustive pairs",sum(1 for _ in cases()))
    print("subgroup depth checks",list(nested()))
    assert 1000*(Q(1,100000)+2*Q(1,2)**20)<Q(2,100)
    for k in (3,4):
        ar=json.loads(Path(f'evolution/sources{k}.json').read_text())
        for n,c in ar['certificates'].items():
            S=c['elements']
            assert len(S)==max(row[n] for row in ar['rows'].values())
            assert feasible(int(n),k,S)
            for changed in [S+S[:1],S+[0],S+[int(n)+1],S+[True],list(range(1,k+1)),list(range(1,2*k,2))]:
                assert not feasible(int(n),k,changed)
            print(k,n,len(S),c['program'])

