// For permutations of 0..n-1 read from stdin (n numbers each) print a shortest sorting word.
// Word code: base 32, first move = least digit, digit 2*i+dir (dir 0 = left rotation of window i), closed by a final digit 1.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
using namespace std; typedef uint64_t u; int n; unsigned F[13];
static inline unsigned rk(u p){unsigned r=0,m=0;for(int i=n-1;i>=0;i--){int x=(p>>(4*i))&15;r+=__builtin_popcount(m&((1u<<x)-1))*F[n-1-i];m|=1u<<x;}return r;}
static inline u mv(u p,int d){int sh=4*(d/2);u w=(p>>sh)&0xffff,b=p&~(0xffffULL<<sh);return b|(((d&1)?((w<<4)|(w>>12)):((w>>4)|(w<<12)))&0xffff)<<sh;}
int main(int c,char**v){n=atoi(v[1]);F[0]=1;for(int i=1;i<=12;i++)F[i]=F[i-1]*i;
 vector<unsigned char>D(F[n],255);u id=0;for(int i=0;i<n;i++)id|=(u)i<<(4*i);vector<u>cur{id},nx;D[rk(id)]=0;int d=0;
 while(cur.size()){nx.clear();d++;for(u p:cur)for(int e=0;e<2*(n-3);e++){u q=mv(p,e);unsigned r=rk(q);if(D[r]==255){D[r]=d;nx.push_back(q);}}cur.swap(nx);}
 int x;while(1){u p=0;for(int i=0;i<n;i++){if(scanf("%d",&x)!=1)return 0;p|=(u)x<<(4*i);}
  __int128 w=0,m=1;int l=D[rk(p)],k=l;while(k){for(int e=0;e<2*(n-3);e++){u q=mv(p,e);if(D[rk(q)]==k-1){w+=m*e;m*=32;p=q;k--;break;}}}
  w+=m;char s[60];int t=0;while(w){s[t++]='0'+(int)(w%10);w/=10;}printf("%d ",l);while(t)putchar(s[--t]);puts("");}}
