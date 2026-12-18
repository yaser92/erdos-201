"""write Base.lean: triples, tables and their literal masks for N points and subsets of size T+1"""
import sys
N,T=int(sys.argv[1]),int(sys.argv[2]); from itertools import combinations
tr=[(a,b,c) for a in range(N) for b in range(a+1,N) for c in range(b+1,N)]
m=lambda p: sum(1<<i for i,t in enumerate(tr) if p(*t))
ONE=sum(1<<(16*j) for j in range(14)); o=open('Data.lean','w',encoding='utf8')
P=lambda *a: print(*a,file=o)
P(f'''import Checker
/-! Tables for {N} points, written by base.py; `Data` proves every entry. -/
namespace G201
set_option maxRecDepth 100000
def pts : Nat := {N}
def sz : Nat := {T+1}
def tris : List Ent := [{', '.join(f'⟨{i},{a},{b},{c}⟩' for i,(a,b,c) in enumerate(tr))}]
def full : Nat := {m(lambda a,b,c:True)}
def incs : List Nat := [{', '.join(str(m(lambda a,b,c:i in (a,b,c))) for i in range(N))}]''')
for i,(a,b,c) in enumerate(tr):
    f=[1 if a<=j<b else -1 if b<=j<c else 0 for j in range(13)]
    w=sum((1+f[j])<<(16*j) for j in range(13))+(1<<208); w2=sum((1-f[j])<<(16*j) for j in range(13))+(1<<208)
    up=m(lambda p,q,r:p<=a and q>=b and r<=c); dn=m(lambda p,q,r:p>=a and q<=b and r>=c); sm=(up|dn)&~(1<<i)
    P(f'def T{i} : Tr := ⟨{a},{b},{c},{1<<i},{w},{w2},{up},{dn},{sm}⟩')
P(f'def trs : List Tr := [{", ".join(f"T{i}" for i in range(len(tr)))}]')
P('end G201')
# subsets in the order used by the search (increasing bitmask)
S=[s for s in range(1<<N) if bin(s).count('1')==T+1]
o=open('subs.txt','w')
for s in S: print(s,m(lambda a,b,c:s>>a&1 and s>>b&1 and s>>c&1),file=o)
