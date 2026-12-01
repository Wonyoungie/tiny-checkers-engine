# Tiny checkers engine (MIT). Iterative-deepening alpha-beta with a TT and
# forced-capture extension; depth is bounded by node counts, never a clock:
# each move gets min(45000, bank/40) nodes from a 22M-node bank per trial.
import json,os,sys,urllib.request as U
E=os.environ["MAKEFUN_ENV_URL"]
def P(p,b):return json.load(U.urlopen(U.Request(E+p,json.dumps(b).encode(),{"content-type":"application/json"})))
S=[];A=[];J=[];M={}
for i in range(32):r=i//4;S.append("abcdefgh"[i%4*2+r%2]+str(r+1))
ix={s:i for i,s in enumerate(S)}
def at(f,r):return ix.get("abcdefgh"[f]+str(r+1)) if 0<=f<8 and 0<=r<8 else None
for i in range(32):
 f="abcdefgh".index(S[i][0]);r=int(S[i][1])-1
 A.append([at(f+x,r+y) for x,y in((-1,1),(1,1),(-1,-1),(1,-1))])
 J.append([at(f+2*x,r+2*y) for x,y in((-1,1),(1,1),(-1,-1),(1,-1))])
 for d in range(4):
  if J[i][d]is not None:M[i,J[i][d]]=A[i][d]
D={"b":(0,1),"w":(2,3),"B":(0,1,2,3),"W":(0,1,2,3)}
O={"b":"w","w":"b"}
Q={"b":"bB","w":"wW"}
R={p:[[(A[i][d],J[i][d])for d in D[p]if A[i][d]is not None]for i in range(32)]for p in"bwBW"}
def jmp(b,i,p,e,path,out,lr):
 n=0
 for a,j in R[p][i]:
  if j is not None and b[a]in e and b[j]==".":
   n=1;q=b[a];b[a]=".";b[j]=p;b[i]="."
   if j//4==lr:out.append(path+(j,))
   else:jmp(b,j,p,e,path+(j,),out,lr)
   b[a]=q;b[j]=".";b[i]=p
 if not n and len(path)>1:out.append(path)
def gen(b,s):
 c=[];q=[];o=Q[s];e=Q[O[s]];lr=7 if s=="b"else 0
 for i in range(32):
  p=b[i]
  if p in o:
   r=R[p][i]
   for a,j in r:
    if j is not None and b[a]in e and b[j]==".":jmp(b,i,p,e,(i,),c,lr if p in"bw"else-1);break
   if not c:
    for a,j in r:
     if b[a]==".":q.append((i,a))
 return c,q
def mv(b,m):
 b=b[:];p=b[m[0]];b[m[0]]="."
 for k in range(len(m)-1):
  if abs(m[k]-m[k+1])>5:b[M[m[k],m[k+1]]]="."
 e=m[-1]
 if p=="b"and e>27:p="B"
 if p=="w"and e<4:p="W"
 b[e]=p;return b
# V[p][i]: value of piece p on square i: man 100 + advance (+8 on the back rank), king 170 (+4 centre)
V={p:[(100+3*(r if p=="b"else 7-r)+8*(r==(0 if p=="b"else 7)))if p in"bw"else 170+4*(0<c<3 and 1<r<6)for i in range(32)for r,c in[(i//4,i%4)]]for p in"bwBW"}
def ev(b,s):
 v=0;my=[];th=[];o=Q[s]
 for i in range(32):
  p=b[i]
  if p==".":continue
  x=V[p][i]
  if p in o:v+=x;my.append(i)
  else:v-=x;th.append(i)
 if len(my)+len(th)<9 and my and th:
  w=my if v>0 else th;l=th if v>0 else my;t=0
  for i in w:
   if b[i].isupper():t+=min(max(abs(i//4-j//4),abs(i%4*2+i//4%2-j%4*2-j//4%2))for j in l)
  v+=-3*t if v>0 else 3*t
 n=len(my)+len(th);return v+v*(24-n)//60
class X(Exception):pass  # raised when a search runs out of nodes
N=0;L=0;T={};B=22000000
def ng(b,s,d,al,be,nc,pl):
 global N
 N+=1
 if N>L:raise X
 if nc>=40:return 0
 c,q=gen(b,s);ms=c or q
 if not ms:return pl-9999
 if d<=0 and not c:return ev(b,s)
 k="".join(b)+s;t=T.get(k);a0=al
 if t:
  if t[0]>=d and(t[2]==0 or t[2]>0 and t[1]>=be or t[2]<0 and t[1]<=al):return t[1]
  if t[3]in ms:ms=[t[3]]+[m for m in ms if m!=t[3]]
 bm=ms[0];o=O[s]
 for m in ms:
  v=-ng(mv(b,m),o,d-1,-be,-al,0 if c else nc+1,pl+1)
  if v>al:al=v;bm=m
  if al>=be:break
 T[k]=(d,al,1 if al>=be else -1 if al<=a0 else 0,bm);return al
def go(g):
 global N,L,T,B
 pos=g["position"].split();b=list(pos[0]);s=pos[1];nc=g.get("no_capture_plies",0)
 lg=g["legal_moves"]
 if len(lg)<2:return lg[0]
 ms=[tuple(ix[m[k:k+2]]for k in range(0,len(m),2))for m in lg]
 N=0;L=max(3000,min(45000,B//40));T={};best=ms[0];cap=abs(ms[0][0]-ms[0][1])>5
 for dp in range(1,40):
  try:
   al=-99999;bm=best
   for m in [best]+[x for x in ms if x!=best]:
    v=-ng(mv(b,m),O[s],dp-1,-99999,-al,0 if cap else nc+1,1)
    if v>al:al=v;bm=m
   best=bm
  except X:break
  if N*3>L or al>9000:break
 B-=N;return lg[ms.index(best)]
while 1:
 g=P("/game",{})
 if g["status"]=="done":break
 while g["status"]=="your_move":g=P("/move",{"game":g["game"],"move":go(g)})
 print(f'game {g["game"]} vs {g.get("opponent")}: {g["outcome"]} by {g["reason"]}, clock {g.get("clock_left_ms")} ms',file=sys.stderr)
