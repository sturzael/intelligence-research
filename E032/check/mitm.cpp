// mitm k n D R : reads arrangements (n numbers a line); decides whether distance to the identity is <= D.
// Ball of radius R around the identity in an open-addressing table; breadth-first from the arrangement with the inversion bound.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
using namespace std; typedef uint64_t u64; typedef vector<u64> V;
int k,n,m; u64 winmask;
static inline u64 L(u64 s,int i){int h=4*i;u64 w=(s>>h)&winmask;w=(w>>4)|((w&15)<<(4*m));return (s&~(winmask<<h))|(w<<h);}
static inline u64 Rr(u64 s,int i){int h=4*i;u64 w=(s>>h)&winmask;w=((w<<4)&winmask)|(w>>(4*m));return (s&~(winmask<<h))|(w<<h);}
int inv(u64 s){int c=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)c+=((s>>4*i)&15)>((s>>4*j)&15);return c;}
V tab;u64 msk;static inline u64 H(u64 x){x*=0x9E3779B97F4A7C15ull;x^=x>>29;x*=0xBF58476D1CE4E5B9ull;return x^(x>>32);}
bool has(u64 s){u64 h=H(s)&msk;while(tab[h]!=~0ull){if(tab[h]==s)return true;h=(h+1)&msk;}return false;}
bool ins(u64 s){u64 h=H(s)&msk;while(tab[h]!=~0ull){if(tab[h]==s)return false;h=(h+1)&msk;}tab[h]=s;return true;}
int main(int c,char**v){k=atoi(v[1]);n=atoi(v[2]);int D=atoi(v[3]),R=atoi(v[4]);int lg=atoi(v[5]);m=k-1;winmask=(1ull<<(4*k))-1;
 tab.assign(1ull<<lg,~0ull);msk=(1ull<<lg)-1;u64 id=0;for(int i=0;i<n;i++)id|=(u64)i<<(4*i);ins(id);V cur{id};u64 tot=1;
 for(int r=0;r<R;r++){V nx;for(u64 s:cur)for(int i=0;i+m<n;i++){u64 a=L(s,i);if(ins(a))nx.push_back(a);a=Rr(s,i);if(ins(a))nx.push_back(a);}cur.swap(nx);tot+=cur.size();}
 V().swap(cur);fprintf(stderr,"ball %d: %llu\n",R,(unsigned long long)tot);
 int x;while(1){u64 p=0;for(int i=0;i<n;i++){if(scanf("%d",&x)!=1)return 0;p|=(u64)x<<(4*i);}
  V q{p};int res=-1;int I=inv(p);if(has(p))res=R; if(m%2==0&&I%2){printf("odd\n");continue;}
  for(int r=1;r<=D-R&&res<0;r++){V nx;int lim=m*(D-r);bool lastl=r==D-R;
   for(u64 s:q){for(int i=0;i+m<n&&res<0;i++)for(int z=0;z<2;z++){u64 a=z?L(s,i):Rr(s,i);if(has(a)){res=R+r;break;}if(!lastl&&inv(a)<=lim)nx.push_back(a);}if(res>=0)break;}
   if(!lastl&&res<0){sort(nx.begin(),nx.end());nx.erase(unique(nx.begin(),nx.end()),nx.end());}
   q.swap(nx);}
  if(res<0)printf(">%d",D);else printf("%d",res);printf(" inv=%d :",I);for(int i=0;i<n;i++)printf(" %d",(int)((p>>4*i)&15));printf("\n");fflush(stdout);}
}
