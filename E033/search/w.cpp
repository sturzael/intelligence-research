// Core language of arXiv 2004.09621, two values. Exhaustive per algorithm; compared with a repaired version of Theorem 12.
// guard: uni threshold u (-1 none), list of mult instructions (thr desc, op 0=min 1=smor). Shares /d. Net per round: hear (-1 none), same.
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 B; typedef long long ll;
struct G{int u; vector<pair<int,int>> m;}; struct N{int h; bool s;};
struct T{int r,ir; vector<G> g;}; int d,n;
int gives(const G&g,int f,int t){ int s=f+t; if(!s) return 4; if(!f||!t) return g.u>=0&&g.u*n<d*s?(f?1:2):4;
  for(auto&p:g.m) if(p.first*n<d*s) return p.second==0?1:(f<t?2:1); return 4;}
int fire(const G&g,int h,int f,int t){int b=n-f-t,r=0; for(int i=0;i<=f;i++)for(int j=0;j<=t;j++){ if(h>=0&&!(h*n<d*(i+j+b))) continue; r|=gives(g,i,j);} return r;}
int id(int f,int t){return f*(n+1)+t;}
// pairs (cp,cq) of final outcomes
int fin(const T&A,const vector<N>&w,const vector<vector<int>>&F,int i,int f,int t,vector<vector<int>>&M){ int&m=M[i][id(f,t)]; if(m>=0)return m; int q=F[i][id(f,t)],res=0;
  if(i==A.r-1){for(int a=0;a<3;a++)for(int b=0;b<3;b++) if(q>>a&1&&q>>b&1&&(!w[i].s||a==b)) res|=1<<(a*3+b);}
  else if(w[i].s){for(int a=0;a<3;a++) if(q>>a&1) res|=fin(A,w,F,i+1,a==0?n:0,a==1?n:0,M);}
  else for(int x=0;x<=n;x++)for(int y=0;x+y<=n;y++){int b=n-x-y; if((x&&!(q&1))||(y&&!(q&2))||(b&&!(q&4)))continue; res|=fin(A,w,F,i+1,x,y,M);}
  return m=res;}
struct Rel{vector<B> to;}; int S(){return 4*(n-1);}
Rel rel(const T&A,const vector<N>&w){ Rel R; R.to.assign(S()*9,0); vector<vector<int>> M(A.r,vector<int>((n+1)*(n+1),-1)),F(A.r,vector<int>((n+1)*(n+1),0));
  for(int i=0;i<A.r;i++)for(int f=0;f<=n;f++)for(int t=0;f+t<=n;t++)F[i][id(f,t)]=fire(A.g[i],w[i].h,f,t);
  for(int s=0;s<S();s++){int z=s/4,xp=s>>1&1,xq=s&1,o=n-2-z,f0=z+!xp+!xq; vector<char> cur((n+1)*(n+1),0),nx; cur[id(f0,n-f0)]=1;
    for(int i=0;i<A.ir-1;i++){nx.assign(cur.size(),0); bool did[8]={0}; for(int f=0;f<=n;f++)for(int t=0;f+t<=n;t++) if(cur[id(f,t)]){int q=F[i][id(f,t)]; if(did[q])continue; did[q]=1;
       if(w[i].s){if(q&1)nx[id(n,0)]=1;if(q&2)nx[id(0,n)]=1;if(q&4)nx[id(0,0)]=1;}
       else for(int x=0;x<=n;x++)for(int y=0;x+y<=n;y++){int b=n-x-y; if((x&&!(q&1))||(y&&!(q&2))||(b&&!(q&4)))continue; nx[id(x,y)]=1;}} cur=nx;}
    bool did[8]={0}; for(int f=0;f<=n;f++)for(int t=0;f+t<=n;t++) if(cur[id(f,t)]){int i=A.ir-1,q=F[i][id(f,t)];
      for(int part=0;part<3;part++){int Q=w[i].s?q&(1<<part):(part==0?q:0); if(!Q||did[Q])continue; did[Q]=1;
        for(int yp=0;yp<3;yp++)if(Q>>yp&1)for(int yq=0;yq<3;yq++)if(Q>>yq&1)
         for(int a0=0;a0<=z;a0++){if(a0&&!(Q&1))break; for(int a1=0;a0+a1<=z;a1++){if(a1&&!(Q&2))break; int ab=z-a0-a1; if(ab&&!(Q&4))continue;
          for(int b0=0;b0<=o;b0++){if(b0&&!(Q&1))break; for(int b1=0;b0+b1<=o;b1++){if(b1&&!(Q&2))break; int bb=o-b0-b1; if(bb&&!(Q&4))continue;
           int yf=a0+b0+(yp==0)+(yq==0),yt=a1+b1+(yp==1)+(yq==1); int z2=a0+ab+b0,xp2=yp==2?xp:yp,xq2=yq==2?xq:yq,s2=z2*4+xp2*2+xq2;
           int D=fin(A,w,F,A.ir,yf,yt,M); for(int c=0;c<9;c++)if(D>>c&1)R.to[s*9+c]|=(B)1<<s2;}}}}}}}
  return R;}
bool hangs(const vector<Rel>&R){int m=S(); B all=(((B)1<<(m-1))-1)*2+1; auto st=[&](const Rel&R,int s){return R.to[s*9+6]|R.to[s*9+7]|R.to[s*9+8];};
  B g=all; while(1){B k=0; for(int s=0;s<m;s++)if(g>>s&1&&(st(R[0],s)&g))k|=(B)1<<s; if(k==g)break; g=k;}
  for(int j=R.size()-1;j>=1;j--){B e=0; for(int s=0;s<m;s++)if(st(R[j],s)&g)e|=(B)1<<s; while(1){B k=e; for(int s=0;s<m;s++)if(st(R[0],s)&e)k|=(B)1<<s; if(k==e)break; e=k;} g=e;} return g!=0;}
bool dis(const vector<Rel>&R){int m=S(),J=R.size()-1; B all=(((B)1<<(m-1))-1)*2+1; vector<B> at((J+1)*4,0); at[0]=all; bool ch=true;
  while(ch){ch=false; for(int j=0;j<=J;j++)for(int st=0;st<4;st++)for(int s=0;s<m;s++)if(at[j*4+st]>>s&1)for(int c=0;c<9;c++){int cp=c/3,cq=c%3,s2=st;
    if(!(st&1)){if(cp==0)s2|=1;else if(cp==1)continue;} if(!(st&2)){if(cq==1)s2|=2;else if(cq==0)continue;}
    for(int g=0;g<2;g++){if(g&&j==J)continue; B x=(g?R[j+1]:R[0]).to[s*9+c]; if(!x)continue; if(s2==3)return true; B&y=at[(j+g)*4+s2]; if(x&~y){y|=x;ch=true;}}}} return false;}
// ---- characterisation
int mk(const G&g){return g.m.empty()?-1:g.m.back().first;}
bool nonpres(const G&g,int h){return g.u>=0&&!g.m.empty()&&h>=max(g.u,mk(g));}
bool solo(const G&g,int h){return g.u>=0&&g.u<=h;}
bool safe12(const T&A){for(auto&g:A.g)if(g.u<0)return false; if(A.g[0].m.empty())return false; for(auto&p:A.g[0].m)if(p.second==0)return false; int c=A.g[A.ir].u; return mk(A.g[0])>=2*(d-c)&&A.g[0].u>=d-c;}
bool safeR(const T&A,const vector<N>&b){for(auto&g:A.g)if(g.u<0)return false; if(A.g[0].m.empty())return false; int h=b[0].h; auto&m=A.g[0].m;
  for(size_t j=0;j<m.size();j++) if(m[j].second==0&&(j==0||m[j-1].first>h))return false;
  int U=max(A.g[0].u,h),M=max(mk(A.g[0]),h); bool nob=h>=mk(A.g[0])&&(h>=A.g[0].u||(h>=d-U&&2*h>=2*d-M)); for(int i=1;i<A.ir;i++) if(!nonpres(A.g[i],b[i].h)) nob=false;
  int c=A.g[A.ir].u; if(nob)c=max(c,b[A.ir].h); return M>=2*(d-c)&&U>=d-c;}
bool decider(const T&A,const vector<N>&w){for(int i=0;i<A.r;i++)if(!solo(A.g[i],w[i].h))return false;return true;}
bool unifier(const T&A,const vector<N>&w,int hb){int h=w[0].h,U=max(A.g[0].u,hb),M=max(mk(A.g[0]),hb); if(!(h>=mk(A.g[0])&&(h>=A.g[0].u||(h>=d-U&&2*h>=2*d-M))))return false;
  for(int i=0;i<A.ir;i++)if(w[i].s){bool ok=true; for(int j=1;j<=i;j++)if(!nonpres(A.g[j],w[j].h))ok=false; for(int j=i+1;j<A.ir;j++)if(!solo(A.g[j],w[j].h))ok=false; if(ok)return true;} return false;}
bool term(const T&A,const vector<vector<N>>&w){for(size_t i=1;i<w.size();i++)if(unifier(A,w[i],w[0][0].h))for(size_t j=i;j<w.size();j++)if(decider(A,w[j]))return true;return false;}
bool asm1(const T&A,const vector<N>&b){for(int i=0;i<A.r;i++){if(A.g[i].u>=0&&A.g[i].u<b[i].h)return false; if(!A.g[i].m.empty()&&mk(A.g[i])<b[i].h)return false; if(!nonpres(A.g[i],b[i].h))break;}return true;}
bool corner(const T&A,const vector<vector<N>>&w){for(auto&x:w)for(int i=0;i<A.r;i++)if(x[i].h==0&&A.g[i].u==0&&mk(A.g[i])==1)return true;return false;}
string show(const T&A,const vector<vector<N>>&w){ostringstream o;o<<"ir="<<A.ir;for(auto&g:A.g){o<<" [u"<<g.u;for(auto&p:g.m)o<<","<<p.first<<(p.second?"smor":"min");o<<"]";}for(size_t j=0;j<w.size();j++){o<<(j?" |":" G");for(auto&x:w[j])o<<" "<<x.h<<(x.s?"=":"");}return o.str();}
G rg(mt19937&R,bool mult,int bias){auto u=[&](int k){return (int)(R()%k);}; G g; g.u=u(8)==0?-1:u(d); if(bias&&u(2))g.u=max(g.u,d-1-u(2)); if(mult&&u(6)){int k=1+(u(4)==0)+(u(12)==0); set<int> s; while((int)s.size()<min(k,d))s.insert(u(d)); for(auto it=s.rbegin();it!=s.rend();++it)g.m.push_back({*it,bias?u(8)!=0:u(2)});} return g;}
int main(int c,char**v){ d=atoi(v[1]); int r=atoi(v[2]),J=atoi(v[3]); ll K=atoll(v[4]); mt19937 R(atoi(v[5])); vector<int> ns; for(int i=6;i<c;i++)ns.push_back(atoi(v[i])); auto u=[&](int k){return (int)(R()%k);};
  ll tot=0,good=0,paperAsm=0,diff12=0,nbad1=0; map<int,ll> missN,missCorner; map<int,vector<string>> ex; vector<string> e1,e12; 
  while(tot<K){T A;A.r=r;A.ir=1+u(r-1); int bias=u(4); for(int i=0;i<r;i++)A.g.push_back(rg(R,i!=A.ir,bias)); if(bias&&u(3)){auto&g=A.g[0]; g.m.clear(); g.m.push_back({min(d-1,2*((d+1)/2)-u(3)),1}); g.u=d-1-u(3)/2; for(auto&h:A.g)if(h.u<0)h.u=u(d);}
    vector<vector<N>> w(1+1+u(J),vector<N>(r)); for(int i=0;i<r;i++){int h=u(3)?-1:u(d); if(u(3)==0)h=min(d-1,max(mk(A.g[i]),0)); w[0][i]={h,false};}
    for(size_t j=1;j<w.size();j++)for(int i=0;i<r;i++){int t=max(A.g[i].u,mk(A.g[i])); int q=u(4); int h=q==0?w[0][i].h+u(d-w[0][i].h):q==1?u(d):t; w[j][i]={max(h,w[0][i].h),u(2)==0};}
    tot++; bool C=safeR(A,w[0])&&term(A,w); good+=C; bool a1=asm1(A,w[0]); paperAsm+=a1; if(a1&&C!=(safe12(A)&&term(A,w))){diff12++; if(e12.size()<4)e12.push_back(show(A,w));}
    bool cor=corner(A,w);
    for(int x:ns){n=x; vector<Rel> Q; for(auto&y:w)Q.push_back(rel(A,y)); bool bad=dis(Q)||hangs(Q); if(C&&bad){nbad1++; if(e1.size()<5)e1.push_back(show(A,w)+" n="+to_string(n));} if(!C&&!bad){missN[n]++; if(!cor)missCorner[n]++; auto&E=ex[n]; if(E.size()<4&&(E.size()<2||!cor))E.push_back((cor?"(corner) ":"")+show(A,w));}}}
  printf("d=%d r=%d J<=%d: %lld algorithms, %lld correct by repaired theorem, %lld obey Assumption 1; there repaired != Theorem 12: %lld\n",d,r,J,tot,good,paperAsm,diff12); for(auto&x:e12)puts(("   T12 differs: "+x).c_str());
  printf(" predicted correct but fails: %lld\n",nbad1); for(auto&x:e1)puts(("   "+x).c_str());
  for(int x:ns){printf(" n=%d: predicted wrong but works: %lld (without corner %lld)\n",x,missN[x],missCorner[x]); for(auto&y:ex[x])puts(("    "+y).c_str());} }
