// Full BFS on S_n, moves = rotate a window of 4 left/right.  Independent verification of the theorem.
// Prints diameter, formula, layer sizes; also checks: inversion number changes by 1 or 3, in absolute value.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
using namespace std; typedef uint64_t u; int n; unsigned F[13];
static inline unsigned rk(u p){unsigned r=0,m=0;for(int i=n-1;i>=0;i--){int x=(p>>(4*i))&15;r+=__builtin_popcount(m&((1u<<x)-1))*F[n-1-i];m|=1u<<x;}return r;}
int inv(u p){int c=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)c+=((p>>4*i)&15)>((p>>4*j)&15);return c;}
int main(int c,char**v){n=atoi(v[1]);F[0]=1;for(int i=1;i<=12;i++)F[i]=F[i-1]*i;
 vector<bool>s(F[n]);u id=0;for(int i=0;i<n;i++)id|=(u)i<<(4*i);vector<u>cur{id},nx;s[rk(id)]=1;int d=0;size_t tot=1;bool ok=true;
 printf("n=%d layers: 1",n);
 while(1){nx.clear();for(u p:cur)for(int i=0;i+4<=n;i++){int sh=4*i;u w=(p>>sh)&0xffff,b=p&~(0xffffULL<<sh);
   u qs[2]={b|((((w<<4)|(w>>12))&0xffff)<<sh),b|((((w>>4)|(w<<12))&0xffff)<<sh)};
   for(u q:qs){unsigned r=rk(q);if(n<=8){int e=abs(inv(q)-inv(p));ok&=(e==1||e==3);}if(!s[r]){s[r]=1;nx.push_back(q);}}}
  if(nx.empty())break;cur.swap(nx);d++;tot+=cur.size();printf(" %zu",cur.size());}
 printf("\n  reached=%zu of %u diam=%d formula=%d %s invstep=%d\n",tot,F[n],d,n*(n-1)/6+1,(tot==F[n]&&d==n*(n-1)/6+1)?"MATCH":"no match",ok);}
