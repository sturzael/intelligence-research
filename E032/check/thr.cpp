// For k,n: look for arrangements with q<=Q noninversions that cannot be sorted in U moves (so D_k(n) > U).
// A path of N moves from p to id has waste mN-inv(p) = 2*(number of wrong crossings). Layered search with a waste budget.
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <unordered_map>
#include <functional>
#include <algorithm>
#include <set>
using namespace std;
typedef string S; int k,n,m;
static int inv(const S&s){int c=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)c+=s[i]>s[j];return c;}
size_t cap;
// returns 1 sortable with at most W wrong crossings, 0 not, -1 cap hit
int solve(const S&p,int W){ S id(n,0);for(int i=0;i<n;i++)id[i]=i; 
  // dfs with memo: best remaining budget already tried
  unordered_map<S,int> memo; bool capped=false;
  function<bool(S&,int,int)> go=[&](S&s,int I,int b)->bool{
    if(I==0)return true; 
    auto it=memo.find(s); if(it!=memo.end()&&it->second>=b)return false;
    if(memo.size()>cap){capped=true;return false;} memo[s]=b;
    for(int j=0;j<=b;j++) for(int i=0;i+m<n;i++){
      int c=0;for(int t=1;t<=m;t++)c+=s[i+t]>s[i]; // wrong crossings if left rot
      if(c==j){rotate(s.begin()+i,s.begin()+i+1,s.begin()+i+m+1);bool r=go(s,I-m+2*j,b-j);rotate(s.begin()+i,s.begin()+i+m,s.begin()+i+m+1);if(r)return true;}
      c=0;for(int t=0;t<m;t++)c+=s[i+t]<s[i+m];
      if(c==j){rotate(s.begin()+i,s.begin()+i+m,s.begin()+i+m+1);bool r=go(s,I-m+2*j,b-j);rotate(s.begin()+i,s.begin()+i+1,s.begin()+i+m+1);if(r)return true;}
    } return false;};
  S s=p; bool r=go(s,inv(p),W); return r?1:capped?-1:0;}
int main(int c,char**v){k=atoi(v[1]);n=atoi(v[2]);int Q=atoi(v[3]);cap=atof(v[4]);m=k-1;
 int C=n*(n-1)/2;int U=(C-1+m-1)/m+m%2;
 S rev(n,0);for(int i=0;i<n;i++)rev[i]=n-1-i; set<S> lay{rev};
 for(int q=0;q<=Q;q++){ int I=C-q; 
   int bud=m*U-I; // total waste allowed
   int bad=0,unk=0,tot=0; S ex;
   if(!(k%2==1&&I%2)){ int N=U; if(k%2==0&&((I+m*N)%2))N--; int w=(m*N-I); if(w>=0){ for(auto&p:lay){tot++;int r=solve(p,w/2);if(r==0){bad++;ex=p;}if(r<0)unk++;} }
     else {printf("k=%d n=%d q=%d inversion bound already exceeds\n",k,n,q);} 
   printf("k=%d n=%d U=%d q=%d wrong-crossings-allowed=%d tested=%d NOT-sortable-in-U=%d unknown=%d",k,n,U,q,w/2,tot,bad,unk);
   if(bad){printf(" e.g.");for(char x:ex)printf(" %d",x);}printf("\n");fflush(stdout);}
   set<S> nx;for(auto p:lay)for(int i=0;i+1<n;i++)if(p[i]>p[i+1]){swap(p[i],p[i+1]);nx.insert(p);swap(p[i],p[i+1]);}lay=nx;}
}
