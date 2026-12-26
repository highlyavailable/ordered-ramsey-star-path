"""fresh direct encoding (one clause per b-subset), CaDiCaL; checks R(b)-1 SAT and R(b) UNSAT
usage: python3 sat.py 2 20   (uses the CaDiCaL that ships with Lean 4.36.0)"""
import itertools,subprocess,os,sys,time
from math import isqrt
from small_defs import alt,ralt
CAD=os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/cadical")
def solve(N,E,b,T):
    e={p:i+1 for i,p in enumerate(itertools.combinations(range(N),2))}   # true=red
    cl=[[-e[x,y],-e[x,z]] for x,y,z in itertools.combinations(range(N),3)]
    cl+=[[e[S[u],S[v]] for u,v in E] for S in itertools.combinations(range(N),b)]
    fn="t%d.cnf"%os.getpid()
    with open(fn,"w") as f:
        f.write("p cnf %d %d\n"%(len(e),len(cl)));f.writelines(" ".join(map(str,c))+" 0\n" for c in cl)
    r=subprocess.run(["nice",CAD,"-q","-n","-t",str(T),fn],capture_output=True).returncode;os.remove(fn)
    if r not in (0,10,20): sys.exit("could not run CaDiCaL at "+CAD)
    return {0:"?",10:"SAT",20:"UNSAT"}[r]   # ? = time limit
if len(sys.argv)!=3: sys.exit(__doc__)
A=[n for n in range(1,99) if isqrt(n)**2!=n];B=[n for n in range(1,99) if n==1 or isqrt(n-1)**2!=n-1]
t0=time.time()
for b in range(int(sys.argv[1]),int(sys.argv[2])+1):
    for nm,k,L in(("alt",alt,A),("ralt",ralt,B)):
        N=L[b-1];print(b,nm,N,solve(N-1,k(b),b,60),solve(N,k(b),b,60),"%.0fs"%(time.time()-t0),flush=True)
