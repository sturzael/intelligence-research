// usage: keep d n
// Test of the sampling lemmas with timestamps, Rep WITHOUT any condition on machine 0 (LKeep.lean).
// KA: sample_keeps, with the condition on machine 0. KB filled_keeps, KC both_keeps. DD: direct fork, both ends are the fork itself (turn for a = b = none, somebody undecided).
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
int d,n,N; int sl(int a){return (d*a+n-1)/n;}
struct St{V x,t;};
int latest(const St&s,int S){int b=-1;for(size_t q=0;q<s.x.size();q++)if(S>>q&1){if(b<0||s.t[q]>s.t[b]||(s.t[q]==s.t[b]&&s.x[q]==0))b=q;}return b<0?-1:s.x[b];}
array<int,2> mv(const St&s){int k=s.x.size();array<int,2>m={0,0};for(int S=1;S<1<<k;S++){int w=latest(s,S);m[w]=max(m[w],__builtin_popcount(S));}return m;}
void states(int k,vector<St>&o){V t(k);function<void(int)>f=[&](int i){if(i==k){set<int>s(t.begin(),t.end());if(*s.rbegin()!=(int)s.size()-1)return;for(int b=0;b<1<<k;b++){V x(k);for(int q=0;q<k;q++)x[q]=b>>q&1;o.push_back({x,t});}return;}for(t[i]=0;t[i]<k;t[i]++)f(i+1);t[i]=0;};f(0);}
St wr(const St&s,const V&y){St r=s;for(size_t q=0;q<y.size();q++)if(y[q]<2){r.x[q]=y[q];r.t[q]=99;}return r;}
int main(int c,char**v){d=atoi(v[1]);n=atoi(v[2]);N=d+1;vector<St>L,S;states(n,L);states(N,S);
 set<vector<int>> ka,kb,kc,dd; int Y=1;for(int i=0;i<n;i++)Y*=3; set<vector<int>> seenL;
 for(auto&s:L){auto m=mv(s);
  for(int yy=0;yy<Y;yy++){V y(n);int a=yy;for(int q=0;q<n;q++){y[q]=a%3;a/=3;}
   auto e=mv(wr(s,y));int cn[3]={0,0,0};for(int q:y)cn[q]++;
   vector<int> key={sl(m[0]),sl(m[1]),sl(e[0]),sl(e[1]),cn[0],cn[1],cn[2]};if(!seenL.insert(key).second)continue;
   kb.insert({key[0],key[1],key[2],key[3],sl(cn[0]),sl(cn[1])});
   kc.insert({key[0],key[1],key[2],key[3],cn[0]>0,cn[1]>0,cn[2]>0});
   for(int i=0;i<=cn[0];i++)for(int j=0;j<=cn[1];j++)for(int k=0;k<=cn[2];k++)if(i+j+k){
     int pres=0; if(i)pres|=1;if(j)pres|=2;if(k)pres|=4;if(cn[0]-i)pres|=8;if(cn[1]-j)pres|=16;if(cn[2]-k)pres|=32;
     for(int q=0;q<3;q++)if(pres>>q&1)ka.insert({key[0],key[1],key[2],key[3],sl(i+j+k),pres,q,(k>0||cn[2]==0)});}
   // direct: sets of z for each y kind: nonempty subsets, limited by the number of machines
   for(int p0=0;p0<8;p0++)for(int p1=0;p1<8;p1++)for(int p2=0;p2<8;p2++){int P[3]={p0,p1,p2};bool ok=true;for(int i=0;i<3;i++){int b=__builtin_popcount(P[i]);if((b>0)!=(cn[i]>0)||b>cn[i])ok=false;}if(!ok||!((p0|p1|p2)>>2&1))continue;
     for(int g=0;g<2;g++){int Q[3]={p0,p1,p2};
       if(g==0){ if(p2&3)continue; for(int w=0;w<2;w++)if((p0|p1|p2)>>w&1)Q[w]|=1<<w; } // G looser
       else { if((p0|p1)&4)continue; for(int w=0;w<2;w++)if(P[w])Q[w]|=1<<w; }
       dd.insert({key[0],key[1],key[2],key[3],Q[0]|Q[1]<<3|Q[2]<<6});}}
  }}
 long tests=0,fa=0,fb=0,fc=0,f4=0,trap=0;
 for(int z=0;z<=n;z++){St s;s.x=V(n,1);s.t=V(n,0);for(int i=0;i<z;i++)s.x[i]=0;auto m=mv(s);bool any=false;for(auto&a:S){bool e=true;for(int t:a.t)if(t)e=false;auto q=mv(a);if(e&&q[0]>=sl(m[0])&&q[1]>=sl(m[1]))any=true;}if(!any)printf("START fails z=%d\n",z);}
 int Y3=1;for(int i=0;i<N;i++)Y3*=3; vector<V> ys(Y3,V(N));for(int a=0;a<Y3;a++){int b=a;for(int j=0;j<N;j++){ys[a][j]=b%3;b/=3;}}
 set<vector<int>> small;
 for(auto&s:S){auto o=mv(s);vector<array<int,2>> g(Y3);vector<int> sg={o[0],o[1]};for(int a=0;a<Y3;a++){g[a]=mv(wr(s,ys[a]));sg.push_back(g[a][0]*8+g[a][1]);}if(!small.insert(sg).second)continue;
  auto show=[&](){for(int j=0;j<N;j++)printf(" %d@%d",s.x[j],s.t[j]);puts("");};
  auto good=[&](int a,const V&k){return g[a][0]>=k[2]&&g[a][1]>=k[3];};
  for(auto&k:ka)if(o[0]>=k[0]&&o[1]>=k[1]){tests++;bool ok=false;for(int a=0;a<Y3&&!ok;a++)if(good(a,k)){int cA=0;bool bad=false,hasq=false;for(int u:ys[a]){if(k[5]>>u&1){cA++;if(u==k[6])hasq=true;}else if(!(k[5]>>(u+3)&1))bad=true;}if(!bad&&cA>=k[4]&&hasq&&(!k[7]||(k[5]>>ys[a][0]&1)))ok=true;}
    if(!ok&&fa++<5){printf("KA fails old %d %d new %d %d slotA %d pres %d q %d small",k[0],k[1],k[2],k[3],k[4],k[5],k[6]);show();}}
  for(auto&k:kb)if(o[0]>=k[0]&&o[1]>=k[1]){tests++;bool ok=false;for(int a=0;a<Y3&&!ok;a++)if(good(a,k)){int c0=0,c1=0;for(int u:ys[a])c0+=u==0,c1+=u==1;if(c0+c1==N&&c0&&c1&&c0>=k[4]&&c1>=k[5])ok=true;}if(!ok&&fb++<5)printf("KB fails\n");}
  for(auto&k:kc)if(o[0]>=k[0]&&o[1]>=k[1]&&k[4]+k[5]==1&&k[6]){tests++;int w=k[5];bool ok=false;for(int a=0;a<Y3&&!ok;a++)if(good(a,k)){bool h=false,b=false,z=false;for(int u:ys[a]){if(u==w)h=true;else if(u==2)b=true;else z=true;}if(h&&b&&!z)ok=true;}if(!ok&&fc++<5){printf("KC fails w=%d",w);show();}}
  for(auto&k:dd)if(o[0]>=k[0]&&o[1]>=k[1]){tests++;int Q[3]={k[4]&7,k[4]>>3&7,k[4]>>6&7};bool ok=false,tr=false;
    for(int a=0;a<Y3&&!ok;a++){bool av=true;int all=0;for(int u:ys[a]){if(!Q[u])av=false;all|=Q[u];}if(!av)continue;
      if(good(a,k)&&(Q[ys[a][0]]&4))ok=true;
      for(int w=0;w<2;w++)if((all>>w&1)&&g[a][1-w]>=d)tr=true;
      for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j&&(Q[ys[a][i]]&1)&&(Q[ys[a][j]]&2))tr=true;}
    if(!ok&&tr)trap++;if(!ok&&!tr&&f4++<5){printf("DD fails old %d %d new %d %d pairs %d %d %d small",k[0],k[1],k[2],k[3],Q[0],Q[1],Q[2]);show();}}
 }
 printf("d=%d n=%d: %zu small classes, %ld tests, KA %ld KB %ld KC %ld DD %ld fail (%ld traps)\n",d,n,small.size(),tests,fa,fb,fc,f4,trap);
}
