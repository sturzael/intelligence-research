// Independent check, no pruning, no inversions: is the arrangement P reachable from the identity in <= 15 moves (k=7, n=14)?
// B7 = all arrangements within 7 moves of the identity (sorted vector, base-14 numbers, moves on byte arrays).
// dist(P) <= 15  <=>  some x within 8 moves of P lies in B7.  Cards relabelled: ball around P = { i -> P[x[i]] : x in ball around id }.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
using namespace std; typedef uint64_t u; int n,k;
u enc(const unsigned char*a){u r=0;for(int i=0;i<n;i++)r=r*n+a[i];return r;}
void dec(u r,unsigned char*a){for(int i=n-1;i>=0;i--){a[i]=r%n;r/=n;}}
template<class F>void each(const unsigned char*a,F f){unsigned char b[20];for(int i=0;i+k<=n;i++){
  memcpy(b,a,n);for(int t=0;t<k;t++)b[i+t]=a[i+(t+1)%k];f(b);
  memcpy(b,a,n);for(int t=0;t<k;t++)b[i+(t+1)%k]=a[i+t];f(b);}}
int main(int c,char**v){k=atoi(v[1]);n=atoi(v[2]);int R=atoi(v[3]);unsigned char a[20],P[20];
 vector<vector<u>> lay;for(int i=0;i<n;i++)a[i]=i;lay.push_back({enc(a)});
 for(int r=0;r<R;r++){vector<u> nx;for(u s:lay[r]){dec(s,a);each(a,[&](unsigned char*b){nx.push_back(enc(b));});}
  sort(nx.begin(),nx.end());nx.erase(unique(nx.begin(),nx.end()),nx.end());
  for(int q=max(0,r-1);q<=r;q++){vector<u> d;set_difference(nx.begin(),nx.end(),lay[q].begin(),lay[q].end(),back_inserter(d));nx.swap(d);}
  nx.shrink_to_fit();printf("layer %d: %zu\n",r+1,nx.size());fflush(stdout);lay.push_back(nx);}
 auto in=[&](u x){for(int r=R;r>=0;r--)if(binary_search(lay[r].begin(),lay[r].end(),x))return r;return -1;};
 int x;while(1){for(int i=0;i<n;i++){if(scanf("%d",&x)!=1)return 0;P[i]=x;}
  int best=99;for(int r=0;r<=R;r++)for(u s:lay[r]){dec(s,a);unsigned char w[20];for(int i=0;i<n;i++)w[i]=P[a[i]];int z=in(enc(w));if(z>=0)best=min(best,r+z);}
  printf("within 2R=%d: %s",2*R,best<99?"yes":"no");if(best<99)printf(" (%d)",best);fflush(stdout);
  if(best==99){bool hit=false;for(u s:lay[R]){dec(s,a);unsigned char w[20];for(int i=0;i<n;i++)w[i]=P[a[i]];each(w,[&](unsigned char*b){if(!hit&&binary_search(lay[R].begin(),lay[R].end(),enc(b)))hit=true;});if(hit)break;}
   printf("; within 2R+1=%d: %s",2*R+1,hit?"yes":"no");}
  printf("\n");fflush(stdout);}
}
