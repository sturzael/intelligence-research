// BFS of the consecutive k-cycle graph, 2 bits/state (dist mod 3), ranks by Lehmer code. usage: bfs k n
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
using namespace std; typedef uint64_t u64;
int k,n; u64 F[21];
// state = nibble-packed; rank via popcount lehmer
static inline u64 rnk(const int*p){u64 r=0;unsigned used=0;for(int i=0;i<n;i++){unsigned b=1u<<p[i];r=r*(n-i)+(p[i]-__builtin_popcount(used&(b-1)));used|=b;}return r;}
static inline void unr(u64 r,int*p){int d[20];for(int i=n-1;i>=0;i--){d[i]=r%(n-i);r/=(n-i);}u64 id=0xFEDCBA9876543210ull;for(int i=0;i<n;i++){int s=4*d[i];p[i]=(id>>s)&15;u64 lo=id&((1ull<<s)-1);id=lo|((id>>s>>4)<<s);}}
int main(int c,char**v){k=atoi(v[1]);n=atoi(v[2]);F[0]=1;for(int i=1;i<=n;i++)F[i]=F[i-1]*i;u64 N=F[n];
 vector<u64>T(N/32+1,~0ull);auto g=[&](u64 i){return (T[i>>5]>>(2*(i&31)))&3;};auto s=[&](u64 i,u64 x){int h=2*(i&31);T[i>>5]=(T[i>>5]&~(3ull<<h))|(x<<h);};
 int p[20];s(0,0);u64 cnt=1,tot=1;int d=0;u64 last=1;vector<u64>L{1};
 vector<u64> PV;while(1){u64 nw=0;vector<u64> V;
  for(u64 w=0;w<T.size();w++){u64 x=T[w];if(x==~0ull)continue;for(int j=0;j<32;j++){ if(((x>>(2*j))&3)!=(u64)(d%3))continue;u64 i=w*32+j;if(i>=N)break;unr(i,p);
   for(int a=0;a+k<=n;a++){int t=p[a];for(int b=a;b<a+k-1;b++)p[b]=p[b+1];p[a+k-1]=t;u64 r=rnk(p);if(g(r)==3){s(r,(d+1)%3);nw++;if(V.size()<200)V.push_back(r);}
    // undo and go the other way
    t=p[a+k-1];for(int b=a+k-1;b>a;b--)p[b]=p[b-1];p[a]=t; t=p[a+k-1];for(int b=a+k-1;b>a;b--)p[b]=p[b-1];p[a]=t; r=rnk(p);if(g(r)==3){s(r,(d+1)%3);nw++;if(V.size()<200)V.push_back(r);}
    t=p[a];for(int b=a;b<a+k-1;b++)p[b]=p[b+1];p[a+k-1]=t;}}}
  if(!nw){for(u64 i:PV){unr(i,p);int c=0;for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)c+=p[x]>p[y];fprintf(stderr,"%d %d :",d,c);for(int x=0;x<n;x++)fprintf(stderr," %d",p[x]);fprintf(stderr,"\n");}break;}PV=V;fprintf(stderr,"# layer %d: %llu\n",d+1,(unsigned long long)nw);d++;tot+=nw;last=nw;}
 long C=n*(n-1)/2,m=k-1;long f=(C-1+m-1)/m+(k%2==0);
 printf("k=%d n=%d diam=%d formula=%ld %s far=%llu states=%llu%s\n",k,n,d,f,d==f?"OK":"--",(unsigned long long)last,(unsigned long long)tot,tot==N||tot*2==N?"":" PARTIAL");}
