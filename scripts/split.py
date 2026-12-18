"""split the search output into modules Cxx.lean, each importing the previous one"""
import sys
src,n=sys.argv[1],int(sys.argv[2]); L=open(src,encoding='ascii').read().split('\n'); head=L[0]; L=[l for l in L[1:] if l.startswith('C')]
tot=sum(map(len,L)); k=0; acc=0; buf=[]; out=[]
for l in L:
    buf.append(l); acc+=len(l)
    if acc>=tot*(k+1)/n: out.append(buf); buf=[]; k+=1
if buf: out.append(buf)
for i,b in enumerate(out):
    open(f'C{i:02}.txt','w',newline='\n').write('\n'.join(b)+'\n')
    open(f'C{i:02}.lean','w',newline='\n').write(f'import {"Tables" if i==0 else f"C{i-1:02}"}\nload_clauses "C{i:02}.txt"\n')
print(head,len(L),'clauses',tot,'bytes',len(out),'modules')
