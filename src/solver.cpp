// Consolidated solver for ICPC 2026 Online Challenge 2 powered by Huawei
// Codeforces contest 2291, Problem A - Multi-Agent Collaboration Routing.
// Base: routing_v10.cpp (only variant legal on every local test family).
// Objective log(g) - c/B - r*2e-6 equals log(score) up to constants.
// Compile: g++ -O2 -std=c++17 -o solver solver.cpp   (add -DDIAG for traces)
#if defined(__GNUC__)&&!defined(__clang__)
#pragma GCC optimize("O3")
#endif
#include <ctime>
#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <vector>
#include <utility>
#include <functional>
#include <cassert>
using namespace std;
using LL=long long;
using Real=double;
using U = unsigned;
using Clock = chrono::steady_clock;
const auto startTime = Clock::now();
Real cpuTime(Real fallback){
#if defined(CLOCK_PROCESS_CPUTIME_ID)
	timespec t;
	if(!clock_gettime(CLOCK_PROCESS_CPUTIME_ID,&t))return t.tv_sec+1e-9*t.tv_nsec;
#endif
	return fallback;
}
Real now(){
	Real w=chrono::duration<Real>(Clock::now()-startTime).count();
	static Real next=0,offset=0,ret=0;
	if(w>=next){
		Real observed=max(cpuTime(w),w*.74)-w;
		offset=clamp(.75*offset+.25*observed,observed-.012,observed+.012);
		next=w+.008;
	}
	return ret=max(ret,w+offset);
}
#ifndef TIME_LIMIT
#define TIME_LIMIT 4.86
#endif
constexpr Real limit=TIME_LIMIT;
struct Random {
	uint64_t x=912345678912345ULL;
	U operator()(){x^=x<<7; x^=x>>9; return U(x);}
	int operator()(int b){return int((uint64_t((*this)())*b)>>32);}
	Real real(){return ((*this)()+0.5)*(1.0/4294967296.0);}
	template<class T> void mix(T *a,int n){for(int i=n-1;i>0;--i) swap(a[i],a[(*this)(i+1)]);}
} rng;
struct Input {
	char buf[65536];int p=0,len=0;
	int get(){
		if(p>=len){len=(int)fread(buf,1,sizeof(buf),stdin);p=0;if(!len)return 0;}
		return buf[p++];
	}
	LL integer(){
		int c=get();while(c&&c<=32)c=get();
		LL x=0;while(c>32){x=10*x+(c-'0');c=get();}return x;
	}
	int scaled(){
		int c=get();while(c&&c<=32)c=get();
		int x=0;while(c>32&&c!='.'){x=x*10+c-'0';c=get();}
		int k=1000;
		if(c=='.')while((c=get())>32){x=x*10+c-'0';k/=10;}
		return x*k;
	}
} in;
constexpr int N=505;
int rawL[N],rawH[N];
int n,m,Q,L0,lo[N],hi[N],O[N],P[N],topo[N];
LL B,base;
Real invB;
vector<int> pre[N],suc[N];
bitset<N> beforeMe[N],afterMe[N];
struct Edge {
	int g,r;
	Edge operator+(Edge b) const {return {g+b.g,r+b.r};}
	Edge operator-(Edge b) const {return {g-b.g,r-b.r};}
};
Edge e[N][N];
using Order=array<int,N>;
struct State {
	Order a{};
	int g=0,r=0; // g includes Q. Both use thousandths.
	LL c=0;
	Real val=-1e100;
	void evaluate(){
		g=Q;r=0;c=base;LL tok=0;
		for(int k=1;k<=n;k++){
			int x=a[k];Edge w=e[a[k-1]][x];
			g+=w.g; r+=w.r;c+=P[x]*tok;tok+=O[x];
		}
		val=(g?log(Real(g)):-100.)-c*invB-r*2e-6;
	}
	bool legal()const{
		bool seen[N]={};
		for(int i=1;i<=n;i++){
			int x=a[i];if(x<1||x>n||seen[x]||i<lo[x]||i>hi[x])return false;
			for(int y:pre[x])if(!seen[y])return false;
			seen[x]=true;
		}
		return true;
	}
};
State best,cheap,hope,reserveRoute;
Real quality=-1e100;
namespace Elite {
State pool[8];
int count;
void offer(const State& s){
	if(s.c>B)return;
	int worst=0,close=0;
	Real delta=1e100;
	for(int i=0;i<count;i++){
		auto &x=pool[i];
		Real d=abs(s.c-x.c)*invB+abs(s.g-x.g)/Real(max(1,s.g))+abs(s.r-x.r)*2e-6;
		if(!d)return;
		if(d<delta)close=i,delta=d;
		if(x.val<pool[worst].val)worst=i;
	}
	int j=delta<.002&&count>=4?close:count<8?count++:worst;
	if(s.val>pool[j].val)pool[j]=s;
}
}
void record(const State& s){
	Elite::offer(s);
	if(s.c<cheap.c||(s.c==cheap.c&&s.val>cheap.val))cheap=s;
	if(s.c<=B&&s.val>best.val){
		if(reserveRoute.val<-1e50&&s.legal()){
			State backup=s;backup.evaluate();
			if(backup.c<=B)reserveRoute=backup;
		}
		best=s;
	}
}
bool have(){return best.val>-1e50;}
void readData(){
	n=int(in.integer());L0=int(in.integer());B=in.integer();invB=1.0/B;
	for(int i=1;i<=n;i++){
		Q+=in.scaled();O[i]=int(in.integer());P[i]=int(in.integer());
		base+=LL(P[i])*L0+in.integer()*O[i];
	}
	for(int i=1;i<=n;i++)for(int j=1;j<=n;j++)e[i][j].g=in.scaled();
	for(int i=1;i<=n;i++)for(int j=1;j<=n;j++)e[i][j].r=in.scaled();
	m=int(in.integer());
	for(int i=0;i<m;i++){
		int u=int(in.integer()),v=int(in.integer());suc[u].push_back(v);pre[v].push_back(u);
	}
	for(int i=1;i<=n;i++){lo[i]=rawL[i]=int(in.integer());hi[i]=rawH[i]=int(in.integer());}
	cheap.c=LL(1)<<61;
	int d[N],cnt=0;
	for(int i=1;i<=n;i++){d[i]=(int)pre[i].size();if(!d[i])topo[++cnt]=i;}
	for(int i=1;i<=n;i++){
		int x=topo[i];
		for(int y:suc[x]){
			beforeMe[y]|=beforeMe[x];beforeMe[y].set(x);
			if(!--d[y])topo[++cnt]=y;
		}
	}
	for(int i=n;i>=1;i--){
		int x=topo[i];
		for(int y:suc[x]){afterMe[x]|=afterMe[y];afterMe[x].set(y);}
	}
	// Tighten windows with transitive predecessor and successor counts.
	for(int step:{1,-1})for(int j=1;j<=n;j++){
		int x=topo[step==1?j:n+1-j],a[N],k=0;
		auto &z=step==1?beforeMe[x]:afterMe[x];
		for(int y=1;y<=n;y++)if(z[y])a[k++]=step==1?lo[y]:n+1-hi[y];
		sort(a,a+k);int u=1;
		for(int i=0;i<k;i++)u=max(u,a[i])+1;
		if(step==1)lo[x]=max(lo[x],u);else hi[x]=min(hi[x],n+1-u);
	}
	for(int x=1;x<=n;x++){
		auto &v=suc[x];
		v.erase(remove_if(v.begin(),v.end(),[&](int y){return (afterMe[x]&beforeMe[y]).any();}),v.end());
		pre[x].clear();
	}
	for(int x=1;x<=n;x++)for(int y:suc[x])pre[y].push_back(x);
}
Real spread;
Real sig(Real x){return .5+.5*x/sqrt(1+x*x);}
Real regulate,clustered;
int rankCost[N],nearEdge[2][N][N],numEdge[2][N];
Real W[N][N];
Real useRoles;
int alike[N][24],ac[N];
void profiles(){
	float f[N][48];
	for(int i=1;i<=n;i++)for(int k=0;k<24;k++){
		int j=1+(k*n+n/2)/24;
		f[i][k*2]=W[i][j];f[i][k*2+1]=W[j][i];
	}
	for(int i=1;i<=n;i++){
		pair<float,int> p[N];int m=0;
		for(int j=1;j<=n;j++)if(i!=j&&!beforeMe[i][j]&&!afterMe[i][j]&&max(lo[i],lo[j])<=min(hi[i],hi[j])){
			float d=0;
			for(int k=0;k<48;k++){
				float dd=f[i][k]-f[j][k];
				d+=dd*dd;
			}
			p[m++]={d,j};
		}
		ac[i]=min(m,24);partial_sort(p,p+ac[i],p+m);
		for(int k=0;k<ac[i];k++)alike[i][k]=p[k].second;
	}
}
void makeLists(const State &s){
	Real alpha=max(1,s.g)*2e-6;
	Real sd=0;
	for(int i=0;i<=n;i++)for(int j=0;j<=n;j++)W[i][j]=e[i][j].g-alpha*e[i][j].r;
	for(int i=1;i<=n;i++){
		Real u=0,v=0;
		for(int j=1;j<=n;j++)if(i!=j){Real x=W[i][j];u+=x;v+=x*x;}
		u/=(n-1);sd+=max(0.,v/(n-1)-u*u);
	}
	spread=max(1.,sqrt(sd/n));
	Real out[N]={},into[N]={};
	for(int dir=0;dir<2;dir++)for(int x=1;x<=n;x++){
		Real a[N];int k=0;
		for(int y=1;y<=n;y++){
			int i=dir?y:x,j=dir?x:y;
			if(i==j||beforeMe[i][j]||hi[i]+1<lo[j]||hi[j]<=lo[i]||(afterMe[i]&beforeMe[j]).any())continue;
			a[k++]=W[i][j];
		}
		if(k){
			int t=min(4,k-1);
			nth_element(a,a+t,a+k,greater<Real>());
			(dir?into[x]:out[x])=a[t];
		}
	}
	for(int dir=0;dir<2;dir++)for(int x=1;x<=n;x++){
		pair<Real,int> v[N];int k=0;
		for(int y=1;y<=n;y++){
			int i=dir?y:x,j=dir?x:y;
			if(i==j||beforeMe[i][j]||hi[i]+1<lo[j]||hi[j]<=lo[i]||(afterMe[i]&beforeMe[j]).any())continue;
			Real gain=W[i][j]-.60*(dir?out[y]:into[y]);
			v[k++]={-gain,y};
		}
		int t=min(60,k);
		partial_sort(v,v+t,v+k);
		numEdge[dir][x]=t;
		for(int i=0;i<t;i++) nearEdge[dir][x][i]=v[i].second;
	}
}
// First saturated deadline prefix.
State construct(int mode,bool rev,Real noise=0){
	auto L=[&](int i){return rev?n+1-hi[i]:lo[i];};
	auto R=[&](int i){return rev?n+1-lo[i]:hi[i];};
	int deadlines[N]={},deg[N],freeList[N],k=0;
	Real key[N];
	for(int i=1;i<=n;i++){
		deadlines[R(i)]++;
		deg[i]=(int)(rev?suc[i]:pre[i]).size();if(!deg[i])freeList[k++]=i;
		key[i]=Real(rev?n+1-rankCost[i]:rankCost[i])/n;
	}
	if(mode==2){
		for(int j=n;j>=1;j--){
			int i=topo[rev?n+1-j:j];
			Real a=key[i];
			for(int y:(rev?pre[i]:suc[i]))a=min(a,.48*key[i]+.52*key[y]);
			key[i]=a;
		}
	}
	int prev=0;
	State s;
	for(int t=1;t<=n;t++){
		int end=t,cnt=deadlines[t];
		if(mode!=0)while(cnt<end-t+1&&end<n){++end;cnt+=deadlines[end];}
		Real bv=1e100;int id=-1;
		for(int h=0;h<k;h++){
			int x=freeList[h];if(L(x)>t||(mode!=0&&R(x)>end))continue;
			Real v=key[x];
			if(mode==0)v+=R(x)*2.;
			if(mode>=3){
				Real f=(rev?W[x][prev]:W[prev][x])/spread;
				v=v*(mode==3?3.:.5)-f+0.65*Real(R(x)-t)/n;
			}
			if(noise)v+=noise*rng.real();
			if(v<bv){bv=v;id=h;}
		}
		assert(id>=0);
		int x=freeList[id];
		freeList[id]=freeList[--k];--deadlines[R(x)];s.a[rev?n+1-t:t]=x;prev=x;
		for(int y:(rev?pre[x]:suc[x]))if(!--deg[y])freeList[k++]=y;
	}
	s.evaluate();record(s);return s;
}
Order tiny;
void enumerate(int i,LL cost,LL tok,U used){
	if(cost>B)return;
	if(i>n){
		int g=Q,r=0;
		for(int j=2;j<=n;j++){Edge z=e[tiny[j-1]][tiny[j]];g+=z.g;r+=z.r;}
		Real val=(g?log(Real(g)):-100.)-cost*invB-r*2e-6;
		if(val>best.val){State s;s.a=tiny;s.g=g;s.r=r;s.c=cost;s.val=val;record(s);}
		return;
	}
	for(int j=1;j<=n;j++)if(!(used>>j&1)&&hi[j]<i)return;
	for(int j=1;j<=n;j++)if(!(used>>j&1)&&lo[j]<=i&&!(beforeMe[j].to_ulong()&~used)){
		tiny[i]=j;
		enumerate(i+1,cost+tok*P[j],tok+O[j],used|(1u<<j));
	}
}
Real expo[65536];
int radius;
Real dualRate=1;
void splice(State a,const State &b);
struct Path {
	Real costWeight=1;
	State s,peak;
	int pos[N],so[N],sp[N],buf[N];
	Real temp,weight;
	int accepted=0;
	int l,r;
	void update(int i,int j){
		for(int t=i;t<=j;t++){
			int x=s.a[t];pos[x]=t;
			so[t]=so[t-1]+O[x];sp[t]=sp[t-1]+P[x];
		}
	}
	void init(const State &a){
		s=peak=a;
		pos[0]=so[0]=sp[0]=0;update(1,n);
		temp=0;weight=1;costWeight=1;l=1;r=n;
	}
	bool right(int x,int last){
		if(last>hi[x])return false;
		for(int y:suc[x])if(pos[y]<=last)return false;
		return true;
	}
	bool left(int x,int first){
		if(first<lo[x])return false;
		for(int y:pre[x])if(pos[y]>=first)return false;
		return true;
	}
	bool blockRight(int x,int last,int from,int to){
		if(last>hi[x])return false;
		for(int y:suc[x])if(pos[y]>=from&&pos[y]<to)return false;
		return true;
	}
	bool blockLeft(int x,int first,int from,int to){
		if(first<lo[x])return false;
		for(int y:pre[x])if(pos[y]>=from&&pos[y]<to)return false;
		return true;
	}
	bool crossOK(int i,int j,int k){
		auto &a=s.a;
		if(j-i<=k-j){
			for(int t=i;t<j;t++)if(!blockRight(a[t],t+k-j,j,k))return false;
			for(int t=j;t<k;t++)if(lo[a[t]]>t-j+i)return false;
		}else{
			for(int t=j;t<k;t++)if(!blockLeft(a[t],t-j+i,i,j))return false;
			for(int t=i;t<j;t++)if(hi[a[t]]<t+k-j)return false;
		}
		return true;
	}
	bool swapOK(int i,int j,int k,int h){
		auto &a=s.a;
		for(int t=i;t<j;t++)if(!blockRight(a[t],t+h-j,j,h))return false;
		for(int t=k;t<h;t++)if(!blockLeft(a[t],t-k+i,i,k))return false;
		int shift=h-k-j+i;
		if(shift<0){for(int t=j;t<k;t++)if(lo[a[t]]>t+shift)return false;}
		if(shift>0){for(int t=j;t<k;t++)if(hi[a[t]]<t+shift)return false;}
		return true;
	}
	// Cost delta comes from crossing pairs.
	LL crossCost(int i,int j,int k)const{
		return LL(so[k-1]-so[j-1])*(sp[j-1]-sp[i-1])-LL(sp[k-1]-sp[j-1])*(so[j-1]-so[i-1]);
	}
	LL swapCost(int i,int j,int k,int h)const{
		return crossCost(i,j,k)+LL(so[h-1]-so[k-1])*(sp[k-1]-sp[i-1])
			 -LL(sp[h-1]-sp[k-1])*(so[k-1]-so[i-1]);
	}
	Edge crossGain(int i,int j,int k)const{
		auto &a=s.a;
		return e[a[i-1]][a[j]]+e[a[k-1]][a[i]]+e[a[j-1]][a[k]]
			 -e[a[i-1]][a[i]]-e[a[j-1]][a[j]]-e[a[k-1]][a[k]];
	}
	Edge swapGain(int i,int j,int k,int h)const{
		auto &a=s.a;
		return e[a[i-1]][a[k]]+e[a[h-1]][a[j]]+e[a[k-1]][a[i]]+e[a[j-1]][a[h]]
			 -e[a[i-1]][a[i]]-e[a[j-1]][a[j]]-e[a[k-1]][a[k]]-e[a[h-1]][a[h]];
	}
	Real diff(Edge w,LL dc)const{
		Real a=max(s.g,1);
		Real u=(max(1,s.g+w.g)-a)/a;
		Real dg=(abs(u)<.012?u*(1-u*(.5-u*(1./3-.25*u))):log1p(u))*a;
		if(!temp&&weight&&s.c<=B&&s.c+dc>B)return -1e105;
		return weight*(dg-a*2e-6*w.r)-costWeight*a*invB*dc;
	}
	bool accept(Edge w,LL dc)const{
		Real d=diff(w,dc);
		return d>=0||d+temp*expo[rng()>>16]>0;
	}
	void save(int i,int k,Edge w,LL dc){
		if(w.g||w.r||dc)accepted++;
		update(i,k-1);
		s.g+=w.g;s.r+=w.r;s.c+=dc;
		s.val=(s.g?log(Real(s.g)):-100.)-s.r*2e-6-s.c*invB;
#ifdef CHECK
		State t=s;t.evaluate();assert(t.legal()&&s.c==t.c&&t.g==s.g&&t.r==s.r);
#endif
		if(s.c<cheap.c||(s.c<=B&&s.val>best.val))record(s);
		if(s.c<=B?(peak.c>B||s.val>peak.val):(peak.c>s.c))peak=s;
	}
	void doCross(int i,int j,int k,Edge w,LL dc){
		auto a=s.a.data();
		int x=j-i,y=k-j;
		if(x<=y){
			if(x==1){int t=a[i];memmove(a+i,a+j,y*sizeof(int));a[k-1]=t;}
			else{memcpy(buf,a+i,x*sizeof(int));memmove(a+i,a+j,y*sizeof(int));memcpy(a+k-x,buf,x*sizeof(int));}
		}else{
			memcpy(buf,a+j,y*sizeof(int));memmove(a+i+y,a+i,x*sizeof(int));memcpy(a+i,buf,y*sizeof(int));
		}
		save(i,k,w,dc);
	}
	void doSwap(int i,int j,int k,int h,Edge w,LL dc){
		auto a=s.a.data();
		int x=j-i,y=h-k;
		if(x==y){for(int t=0;t<x;t++)swap(a[i+t],a[k+t]);}
		else{
			memcpy(buf,a+i,x*sizeof(int));memcpy(buf+x,a+k,y*sizeof(int));
			memmove(a+i+y,a+j,(k-j)*sizeof(int));memcpy(a+i,buf+x,y*sizeof(int));memcpy(a+h-x,buf,x*sizeof(int));
		}
		save(i,h,w,dc);
	}
	void tryCross(int i,int j,int k){
		auto &a=s.a;
		if(hi[a[i]]<i+k-j||lo[a[j]]>i)return;
		Edge w=crossGain(i,j,k);LL dc=crossCost(i,j,k);
		if(accept(w,dc)&&crossOK(i,j,k))doCross(i,j,k,w,dc);
	}
	void trySwap(int i,int j,int k,int h){
		auto &a=s.a;
		if(hi[a[i]]<i+h-j||lo[a[k]]>i)return;
		Edge w=swapGain(i,j,k,h);LL dc=swapCost(i,j,k,h);
		if(accept(w,dc)&&swapOK(i,j,k,h))doSwap(i,j,k,h,w,dc);
	}
	int near(int x,int dir,int lim){
		int k=min(lim,numEdge[dir][x]);
		if(!k)return -1;
		int h=rng(k);int y=nearEdge[dir][x][h];return pos[y];
	}
	void targeted(int lim,U u){
		int i=l+rng(r-l+2);
		auto &a=s.a;
		auto regret=[&](int t){
			int x=a[t-1],y=a[t];
			return W[x][nearEdge[0][x][0]]+W[nearEdge[1][y][0]][y]-2*W[x][y];
		};
		if(u&8){
			int t=l+rng(r-l+2);
			if(regret(t)>regret(i))i=t;
		}
		int j=(u&1)?near(a[i-1],0,lim):near(a[i],1,lim)+1;
		if(j<l||j>r+1||j==i)return;
		if(!(u&1))swap(i,j);
		if(i>j+1){
			if(hi[a[j]]<j+1||lo[a[i-1]]>i-2)return;
			int k=j+1+rng(i-j-1);
			if(u&2){
				int q=near(a[j-1],0,lim);
				if(q>j&&q<i)k=q;
			}
			if(u&4){
				int q=near(a[i],1,lim)+1;
				if(q>j&&q<i)k=q;
			}
			tryCross(j,k,i);
		}else if(i<j){
			int d=(u>>4)&3;
			int k=d==0?j+1+rng(4):d==1?i-1-rng(4):d==2?near(a[i],1,lim)+1:near(a[j-1],0,lim);
			if(k>j&&k<=r+1)tryCross(i,j,k);
			else if(k<i&&k>=l)tryCross(k,i,j);
			else if(j<r+1&&(i==l||(u&4)))tryCross(i,j,j+1+rng(min(r+1-j,6)));
			else if(i>l) tryCross(i-1-rng(min(i-l,6)),i,j);
		}
	}
	void guided(int lim,U u){
		int i=l+rng(r-l+2),j;
		if(u&1){
			j=near(s.a[i-1],0,lim);
		}else{
			j=near(s.a[i],1,lim)+1;
		}
		if(j<l||j>r+1||j==i)return;
		if(!(u&1))swap(i,j);
		int k;
		if(i<j){
			if((u&6)==0)k=j+1+rng(4);
			else if((u&6)==2)k=i-1-rng(4);
			else if(u&2)k=near(s.a[i],1,lim)+1;
			else k=near(s.a[j-1],0,lim);
			if(k>j&&k<=r+1)tryCross(i,j,k);
			else if(k<i&&k>=l)tryCross(k,i,j);
		}else if(i>j+1){
			if((u&6)==0)k=j+1+rng(min(5,i-j-1));
			else if((u&6)==2)k=i-1-rng(min(5,i-j-1));
			else if(u&2)k=near(s.a[j-1],0,lim);
			else k=near(s.a[i],1,lim)+1;
			if(k>j&&k<i)tryCross(j,k,i);
		}
	}
	void propose(int rad,int lim,int guide){
		U u=rng();int op=u&255;
		if(guide&&op<47*useRoles){
			int i=l+rng(r-l+1),x=s.a[i];
			if(!ac[x])return;
			int j=pos[alike[x][rng(min(ac[x],lim+2))]];
			if(j<l||j>r||i==j)return;
			if(j<i)swap(i,j);
			int k=u>>8&7;
			if(k<4&&j>i+1)trySwap(i,i+1,j,j+1);
			else if(k<6)tryCross(i,i+1,j+1);
			else tryCross(i,j,j+1);
			return;
		}
		if(op<guide){if((u>>24)<256*clustered)targeted(lim,u>>8);else guided(lim,u>>8);return;}
		int d=(u>>8)&7;
		int span=d<2?4:(d<4?12:(d==7?rad*3:rad));
		int len=2+rng(min(r-l,span));
		int i=l+rng(r-l+2-len),h=i+len;
		if((u>>12&7)<5||len==2){
			int z=(u>>16)&7;
			int x=z<3?1:(z<5?min(2,len-1):1+rng(len-1));
			if(u>>31)x=len-x;
			tryCross(i,i+x,h);
		}else{
			int b=(u>>16)&15;
			int x=1,y=1;
			if(b>=6){
				x=1+rng(min(len-2,(b<14?5:len)));
				y=(b<10&&x*2<len)?x:1+rng(min(len-1-x,(b<14?5:len)));
			}
			trySwap(i,i+x,h-y,h);
		}
	}
	LL trials[3]={},hits[3]={};
	Real hit[3]={.01,.01,.01};
	// Segment reversal or displacement cycle.
	void permute(int d){
		int k=3+rng(min(d==1?7:4,r-l-1)),t[9],x[9],y[9];
		auto &a=s.a;
		int q=l+rng(r-l+1-(d==1?k-1:0));
		for(int j=0;j<k;j++){
			t[j]=q;x[j]=a[q];
			if(j+1==k)break;
			if(d==1){q++;continue;}
			int p=rng(2)?near(a[q-1],0,10):near(a[q+1],1,10);
			if(p<l||p>r||p==q)p=q+rng(13)-6;
			if(p<l||p>r||lo[a[p]]>q||hi[a[p]]<q)return;
			for(int h=0;h<=j;h++)if(t[h]==p)return;
			q=p;
		}
		for(int j=0;j<k;j++)y[j]=x[d==1?k-j-1:(j+1)%k];
		if(d==2)for(int j=1;j<k;j++)
			for(int h=j;h&&t[h-1]>t[h];h--){
				swap(x[h-1],x[h]);swap(y[h-1],y[h]);swap(t[h-1],t[h]);
			}
		int i=t[0],h=t[k-1]-i;
		for(int j=0;j<k;j++)if(lo[y[j]]>t[j]||hi[y[j]]<t[j])return;
		Edge w{};LL dc=0,gap=0;
		for(int j=0;j<k;j++){
			int q=t[j],u=x[j],v=y[j],b=a[q-1],c=a[q+1];
			w=w+e[b][v]+e[v][c]-e[b][u]-e[u][c];
			dc+=(P[v]-P[u])*(so[q-1]+gap)+LL(O[v]-O[u])*(sp[n]-sp[q]);
			gap+=O[v]-O[u];a[q]=v;pos[v]=q;
		}
		bool ok=accept(w,dc);
		for(int j=0;j<k&&ok;j++)ok=left(y[j],t[j])&&right(y[j],t[j]);
		if(ok)save(i,i+h+1,w,dc);
		else for(int j=0;j<k;j++)a[t[j]]=x[j],pos[x[j]]=t[j];
	}
	State descend(State st,Real wg,Real until,int passes,int maxLen=3){
		init(st);weight=wg;
		int ids[N];iota(ids,ids+n,1);
		for(int z=0;z<passes&&now()<until;z++){
			if(wg)costWeight=s.c<=B?1.:max(2.*costWeight,dualRate);
			int changes=0;rng.mix(ids,n);
			for(int u=0;u<n;u++){
				int i=pos[ids[u]];
				Real bv=1e-7;int bi=0,bj=0,bk=0,bh=0;
				for(int len=1;len<=maxLen&&i+len<=n+1;len++){
					int j=i+len;
					for(int k=j+1;k<=n+1;k++){
						if(lo[s.a[k-1]]>k-1-len)break;
						bool ok=true;
						for(int f=i;f<j;f++)if(!blockRight(s.a[f],f+k-j,j,k)){ok=false;break;}
						if(!ok)break;
						Real v=diff(crossGain(i,j,k),crossCost(i,j,k));
						if(v>bv)bv=v,bi=i,bj=j,bk=k,bh=0;
					}
					for(int k=i-1;k>0;k--){
						if(hi[s.a[k]]<k+len)break;
						bool ok=true;
						for(int f=i;f<j;f++)if(!blockLeft(s.a[f],f+k-i,k,i)){ok=false;break;}
						if(!ok)break;
						Real v=diff(crossGain(k,i,j),crossCost(k,i,j));
						if(v>bv)bv=v,bi=k,bj=i,bk=j,bh=0;
					}
				}
				int x=s.a[i];
				for(int j=lo[x];j<=hi[x];j++){
					int f=min(i,j),g=max(i,j);
					if(f+1>=g||!right(s.a[f],g)||!left(s.a[g],f))continue;
					Real v=diff(swapGain(f,f+1,g,g+1),swapCost(f,f+1,g,g+1));
					if(v>bv)bv=v,bi=f,bj=f+1,bk=g,bh=g+1;
				}
				if(bi){
					if(bh)doSwap(bi,bj,bk,bh,swapGain(bi,bj,bk,bh),swapCost(bi,bj,bk,bh));
					else doCross(bi,bj,bk,crossGain(bi,bj,bk),crossCost(bi,bj,bk));
					changes++;
				}
			}
			if(!changes)break;
		}
		return wg?peak:s;
	}
	State anneal(State st,Real end,Real hiT,Real loT,int a=1,int b=0,bool costOnly=false){
		init(st);l=a;r=b?b:n;
		Real t=now(),dur=end-t;if(dur<=0)return st;
		Real logRatio=log(loT/hiT);
		int rad=min(radius,r-l);
		weight=costOnly?0:1;
		costWeight=costOnly?1:dualRate;
		Real offset=0;
		do{
			Real p=(now()-t)/dur;
			temp=hiT*exp(logRatio*p+offset);
			accepted=0;
			if(!costOnly&&(costWeight>1||s.c>B)){
				Real gap=(s.c-B)/max(B*1e-5,Real(B-cheap.c));
				costWeight=clamp(costWeight*exp(clamp(gap,-1.,1.)*(.085+.22*p)),1.,1e8);
			}
			int lim=p<.45?24:(p<.75?12:7);
			int guide=costOnly?0:(rad>=28?(int(45+p*100+clustered*(20+30*p))):int(16+p*55));
			for(int z=0;z<4096;z++)propose(rad,lim,guide);
			if(!costOnly&&r-l>=2&&dur>.019){
				trials[0]+=4096;hits[0]+=accepted;
				hit[0]=.93*hit[0]+.07*accepted/4096;
				for(int d=1;d<=2;d++){
					int at=accepted,count=2+int(38*hit[d]/(hit[d]+hit[0]+.0002));
					for(int z=0;z<count;z++)permute(d);
					trials[d]+=count;hits[d]+=accepted-at;
					hit[d]=.93*hit[d]+.07*(accepted-at)/count;
				}
			}
			if(!costOnly&&regulate){
				Real target=(dur>.019?156.:44.)*exp(-6.3*p);
				offset=max(-1.6,min(1.6,offset+.048*regulate*max(-2.,min(2.,log((target+.15)/(accepted+.15))))));
			}
		}while(now()<end);
		if(!costOnly&&have())splice(best,s);
		return peak;
	}
} path;
// Branch on a shortest subtour and repair the matching.
namespace Assignment {
struct Match {
	Real u[N],v[N];int x[N],y[N];
	void clear(){
		for(int i=0;i<=n;i++)u[i]=v[i]=0,x[i]=y[i]=-1;
	}
};
Real cost[N][N],stop,inc,factor;
bool banned[N][N],locked[N];
int visits;
Real total(const Match &a){
	Real d=0;
	for(int i=0;i<=n;i++)d+=cost[i][a.x[i]];
	return d;
}
bool augment(Match &a,int root){
	int par[N],list[N],cnt=0,done[N],dn=0;
	Real dist[N];for(int i=0;i<=n;i++)if(a.y[i]<0||!locked[a.y[i]])list[cnt++]=i;
	fill(dist,dist+n+1,1e100);
	int row=root;Real cur=0;
	while(true){
		int choice=-1;Real mn=1e90;
		for(int h=0;h<cnt;h++){
			int j=list[h];Real c=cur+cost[row][j]-a.u[row]-a.v[j];
			if(c<dist[j]&&!banned[row][j])dist[j]=c,par[j]=row;
			if(dist[j]<mn)mn=dist[j],choice=h;
		}
		if(choice<0||mn>=1e14)return false;
		int col=list[choice];list[choice]=list[--cnt];cur=mn;
		row=a.y[col];
		if(row==-1){
			a.u[root]+=cur;
			for(int i=0;i<dn;i++){
				int j=done[i];a.v[j]-=cur-dist[j];a.u[a.y[j]]+=cur-dist[j];
			}
			while(col!=-1){int x=par[col],old=a.x[x];a.x[x]=col;a.y[col]=x;col=old;}
			return true;
		}
		done[dn++]=col;
	}
}
int components(const Match &a,int *id,int &small){
	fill(id,id+n+1,-1);
	int c=0,mini=N+1;small=0;
	for(int i=0;i<=n;i++)if(id[i]<0){
		int z=0;for(int j=i;id[j]<0;j=a.x[j])id[j]=c,z+=!locked[j];
		if(z<mini)small=i,mini=z;
		c++;
	}
	return c;
}
void save(const Match &a){
	State st;
	for(int i=1;i<=n;i++)st.a[i]=a.x[st.a[i-1]];
	if(!st.legal())return;
	st.evaluate();record(st);
	inc=min(inc,total(a));
}
void patch(Match a){
	int id[N],small;
	while(components(a,id,small)>1){
		if(now()>stop)return;
		Real d=1e80;int x=-1,y=-1;
		for(int i=0;i<=n;i++)for(int j=0;j<i;j++)if(id[i]!=id[j]){
			Real v=cost[i][a.x[j]]+cost[j][a.x[i]]-cost[i][a.x[i]]-cost[j][a.x[j]];
			if(v<d)d=v,x=i,y=j;
		}
		if(x<0)return;
		swap(a.x[x],a.x[y]);
	}
	save(a);
}
Match sub[84];
void branch(int dep){
	if(dep>=82||now()>=stop||++visits>200000)return;
	Match &a=sub[dep];
	if(total(a)>=inc-1e-6)return;
	int id[N],small;
	if(components(a,id,small)==1){save(a);return;}
	int row[N],cnt=0;
	for(int i=0;i<=n;i++)if(id[i]==id[small]&&!locked[i])row[cnt++]=i;
	for(int i=0;i<cnt&&now()<stop;i++){
		int x=row[i],y=a.x[x];
		Match &b=sub[dep+1];b=a;b.x[x]=b.y[y]=-1;
		banned[x][y]=true;
		if(augment(b,x))branch(dep+1);
		banned[x][y]=false;
		locked[x]=true;
	}
	for(int i=0;i<cnt;i++)locked[row[i]]=false;
}
void run(Real finish,bool exact){
	stop=finish;visits=0;
	for(int round=0;round<(exact?4:1)&&now()<stop;round++){
		factor=max(1,best.g)*2e-6;inc=0;
		for(int i=0;i<=n;i++)for(int j=0;j<=n;j++){
			cost[i][j]=factor*e[i][j].r-e[i][j].g;
			if(i==j||(i==0&&lo[j]>1)||(j==0&&hi[i]<n) ||
				(i&&j&&(lo[i]>=hi[j]||hi[i]+1<lo[j]||beforeMe[i][j]||(afterMe[i]&beforeMe[j]).any())))
				cost[i][j]=1e16;
		}
		for(int i=0;i<=n;i++)inc+=cost[best.a[i]][best.a[i+1]];
		Match &a=sub[0];a.clear();
		for(int i=0;i<=n;i++)if(!augment(a,i)||now()>=stop)return;
		int prev=best.g;
		patch(a);
		if(exact&&(!round&&prev!=best.g))continue;
		if(exact)branch(0);
		if(best.g==prev)break;
	}
}
}
// Bidirectional prefix cache. A reversed prefix keys the complementary set.
// Verify every promising join by reconstructing the complete order.
namespace Bank {
using H=uint64_t;
constexpr int S=1<<20,L=1<<22;
// A row omits Q, the constant cost and all cross-boundary prices.
// id traces a path of (parent index, 9-bit vertex) pairs.
struct Row { H h; LL c; int g,r; U id; int x; };
struct Pair {Row r[2];};
struct Work {Row a;int tok,pr;};
// 2 orientations x 2 endpoints per set. Allocate on the first full sweep.
// 128 MiB for the table, 16 MiB for the shared paths.
Pair *memo;
U *links;
U at;
H key[N],all,epoch;int priceTotal;
bool rev,active;
Work f[2][4096];
LL queries,joins,hits;
void open(int width){
	priceTotal=0;for(int x=1;x<=n;x++)priceTotal+=P[x];
	if(!memo){
		memo=new Pair[2*S]{};
		links=new U[L];
		H k=312309881;
		for(H &x:key){
			x=k+=0x9e3779b97f4a7c15ULL;
			x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
			x=(x^(x>>27))*0x94d049bb133111ebULL;
			x^=x>>31;
		}
		for(int x=1;x<=n;x++)all^=key[x];
	}
	// A new key salt invalidates old path references when the arena wraps.
	if(!at||at+n*width+n>=L){epoch+=0x27b3fb209cabdf91ULL;at=1;}
	f[0][0]={{rev?epoch^all:epoch,0,0,0,0,0},0,0};
}
void add(const Order &a,int l,int r,U par,int t,int j,int cut,State &ans){
	auto &w=f[t&1][j];w=f[1-(t&1)][par];
	Row &p=w.a;
	for(int k=l;k<r;k++){
		int x=a[k];auto z=e[p.x][x];
		p.g+=z.g;p.r+=z.r;p.c+=LL(P[x])*w.tok;w.tok+=O[x];w.pr+=P[x];p.h^=key[x];
		links[at]=(p.id<<9)|U(x);p.id=at++;p.x=x;
	}
	U u=(p.h&(S-1))*2;
	queries++;
	auto &v=memo[u+!rev];
	for(auto &b:v.r){
		if(b.h!=p.h||!b.id)continue;
		joins++;
		auto z=e[p.x][b.x];int g=Q+p.g+b.g+z.g,rr=p.r+b.r+z.r;
		// Every output on the left is read by every agent on the right.
		LL cost=base+p.c+b.c+LL(w.tok)*(priceTotal-w.pr);
		if(cost>B||!g)continue;
		Real score=log(Real(g))-rr*2e-6-cost*invB;
		if(score<=ans.val+1e-11)continue;
		State s;int i=cut;
		for(U h=p.id;h&&i>1;h=links[h]>>9)s.a[--i]=links[h]&511;
		if(i!=1)continue;
		i=cut;for(U h=b.id;h&&i<=n;h=links[h]>>9)s.a[i++]=links[h]&511;
		if(i!=n+1||!s.legal())continue;
		s.evaluate();if(s.c<=B&&s.val>ans.val)ans=s,hits++;
	}
	auto &d=memo[u+rev];
	// Linearized scores guide eviction only. Final comparisons use the log score.
	auto merit=[](const Row& a){return a.g-best.g*(a.r*2e-6+a.c*invB);};
	int x=0;
	if(d.r[0].h==p.h){
		if(d.r[0].x==p.x)x=0;
		else if(d.r[1].h!=p.h||d.r[1].x==p.x)x=1;
		else x=merit(d.r[0])>merit(d.r[1]);
	}
	if(d.r[x].h!=p.h||merit(p)>merit(d.r[x]))d.r[x]=p;
}
}

// Reverse the path, transpose edges and exchange output lengths with prices.
void mirror(){
	Bank::rev=!Bank::rev;
	for(int i=0;i<Elite::count;i++){auto &a=Elite::pool[i].a;reverse(a.begin()+1,a.begin()+n+1);}
	reverse(best.a.begin()+1,best.a.begin()+n+1);
	reverse(cheap.a.begin()+1,cheap.a.begin()+n+1);
	reverse(reserveRoute.a.begin()+1,reserveRoute.a.begin()+n+1);
	reverse(hope.a.begin()+1,hope.a.begin()+n+1);
	reverse(topo+1,topo+n+1);
	for(int x=1;x<=n;x++){
		rankCost[x]=n+1-rankCost[x];
		swap(rawL[x],rawH[x]);rawL[x]=n+1-rawL[x];rawH[x]=n+1-rawH[x];
		swap(O[x],P[x]);swap(lo[x],hi[x]);lo[x]=n+1-lo[x];hi[x]=n+1-hi[x];
		swap(pre[x],suc[x]);swap(beforeMe[x],afterMe[x]);
		swap(numEdge[0][x],numEdge[1][x]);
		for(int i=0;i<60;i++)swap(nearEdge[0][x][i],nearEdge[1][x][i]);
		for(int y=1;y<x;y++)swap(e[x][y],e[y][x]),swap(W[x][y],W[y][x]);
	}
}

// Join parents at equal-set cuts, retaining cost vs. merit tradeoffs.
void splice(State a,const State &b){
	constexpr int H=60;
	struct Item {LL c; Real v; int from;};
	static Item layer[N][2*H],tmp[2*H];
	bitset<N> diff;
	int left[N],m=0,l=1,sz[2]={1,0};
	Real alpha=a.g*2e-6,f=a.g*invB;
	const Order *route[2]={&a.a,&b.a};
	layer[0][0]={base,0.,0};
	LL tok=0;
	for(int i=1;i<=n;i++){
		diff.flip(a.a[i]);diff.flip(b.a[i]);
		if(diff.any())continue;
		left[++m]=l;
		int size[2]={};
		for(int d=0;d<1+(i!=l);d++){
			const auto &p=*route[d];
			Real v=0;LL c=0,z=tok;
			for(int j=l;j<=i;j++){
				int x=p[j];c+=z*P[x];z+=O[x];
				if(j>l){auto w=e[p[j-1]][x];v+=w.g-alpha*w.r;}
			}
			Real add[2];
			for(int h=0;h<2;h++){
				auto w=e[(*route[h])[l-1]][p[l]];
				add[h]=v+w.g-alpha*w.r-c*f;
			}
			int at=0,bt=0,k=0;
			while(at<sz[0]||bt<sz[1]){
				int h=at==sz[0]||(bt<sz[1]&&layer[m-1][at].c>layer[m-1][H+bt].c);
				int q=h?H+bt++:at++;auto u=layer[m-1][q];
				Real val=u.v+add[h];LL cost=u.c+c;
				if(k&&tmp[k-1].v>=val)continue;
				if(k&&tmp[k-1].c==cost)--k;
				tmp[k++]={cost,val,q};
			}
			size[d]=min(k,H);
			if(k<=H)copy(tmp,tmp+k,layer[m]+d*H);
			else for(int j=0;j<H;j++)layer[m][d*H+j]=tmp[j*(k-1)/(H-1)];
		}
		for(;l<=i;l++)tok+=O[a.a[l]];
		sz[0]=size[0];sz[1]=size[1];
	}
	for(int d=0;d<2;d++)if(sz[d]){
		int j=d*H+sz[d]-1;
		while(j>d*H&&layer[m][j].c>B)j--;
		State z;
		for(int t=m,r=n+1;t;t--){
			int p=left[t];const auto &u=*route[j/H];
			copy(u.begin()+p,u.begin()+r,z.a.begin()+p);
			j=layer[t][j].from;r=p;
		}
		z.evaluate();
#ifdef CHECK
		assert(z.legal());
#endif
		record(z);
	}
}

namespace Elite {
// Relink elite paths while protecting shared arcs.
void search(Real end){
	for(int it=0;it<2*count&&now()<end;it++){
		State b=pool[rng(count)];
		if(b.val==best.val)continue;
		splice(best,b);
		int to[N]={};
		State a=best;
		if(it&1)swap(a,b);
		path.init(a);
		auto &p=path.s.a;
		for(int i=0;i<=n;i++)to[b.a[i]]=b.a[i+1];
		for(int h=0;h<18&&now()<end;h++){
			int l=0,m=0,r=0;
			Real high=-1e100;
			auto move=[&](int i,int j,int k){
				if(i<1||k>n+1||j<=i||k<=j)return;
				Real d=path.diff(path.crossGain(i,j,k),path.crossCost(i,j,k));
				if(d>high&&path.crossOK(i,j,k))high=d,l=i,m=j,r=k;
			};
			for(int t=1;t<=n;t++){
				int i=path.pos[b.a[t-1]]+1,j=path.pos[b.a[t]];
				if(i==j)continue;
				int k=j+1,q=i-1;
				while(k<=n+1&&to[p[k-1]]==p[k])k++;
				while(q&&to[p[q-1]]==p[q])q--;
				if(i<j)move(i,j,k),move(q,i,j);
				else move(j,k,i),move(j,q,i);
			}
			if(!l)break;
			path.doCross(l,m,r,path.crossGain(l,m,r),path.crossCost(l,m,r));
		}
		splice(best,path.s);
	}
}
}
// A mask tracks promotions past the oldest unplaced block.
namespace Sweep {
using M=uint64_t;
struct Label {
	M z;
	Real v,rank,tail;
	int x,q,at;
	U link;
};
const int HS=1<<16, MAX=4096;
Label buf[2][HS+1];
int stamp[HS],slot[HS],gen,off[N];
M need[N],open[N][N],urgent[N][N],good[N][9];
struct Block{int l,r,first,last,L,R,sz,op,pr;} b[N];
// A block packs output and input-price sums into independent 32-bit halves.
M packed[N][256],prefix[N];
Real adj[N][N];

vector<U> hist;
int alt[N];
State extra;
Real heat;
State run(State s,Real end,int w,int width,Real slack,Real penalty,Real join,Real lambda=1.,bool explore=false,int left=1,int right=0){
	if(!right)right=n;
	// The reference is passed by value because recording a join may replace best.
	State meet=best;
	bool collect=Bank::active&&left==1&&right==n&&n*width+500<Bank::L;
	if(collect&&!Bank::memo&&limit-now()<.22)collect=false;
	if(collect)Bank::open(width);
	const auto &a=s.a;
	if(hist.empty())hist.resize((n+1)*MAX);
	assert(width<=MAX&&w<=62);
	Real alpha=max(1,s.g)*2e-6,f=max(1,s.g)*invB;
	f*=lambda;
	int pos[N]={},m=0;
	Real gain[N]={},avg=(s.g-Q-alpha*s.r)/(n-1);
	for(int i=left;i<=right;i++){
		Edge z=e[a[i-1]][a[i]];
		Real v=z.g-alpha*z.r;
		if(i==left||!join||rng.real()>=join+clamp(.36*(v-avg)/spread,-.4,.22)){
			b[++m]={i,i,a[i],a[i],1,n,0,0,0};
			gain[m]=v;
		}
		Block &t=b[m];int x=a[i];pos[x]=m;
		t.L=max(t.L,lo[x]-t.sz);t.R=min(t.R,hi[x]-t.sz);
		t.sz++;t.op+=O[x];t.pr+=P[x];t.last=x;t.r++;
	}
	if(m<2)return s;
	b[0].last=a[left-1];
	b[m+1]={right+1,right+1,a[right+1],0,0,0,0,0,0};
	auto z=e[a[right]][a[right+1]];
	gain[m+1]=z.g-alpha*z.r;
	w=min(w,m-1);
	for(int i=1;i<=m;i++){
		need[i]=0;
		for(int j=b[i].l;j<b[i].r;j++)
			for(int x:pre[a[j]])if(pos[x]&&pos[x]<i&&i-pos[x]<64)need[i]|=1ULL<<(63+pos[x]-i);
	}
	for(int i=1;i<=m;i++){
		for(int j=0;j<8&&i+j<=m;j++){
			int r=1<<j;
			M a=(M(b[i+j].op)<<32)+b[i+j].pr;
			for(int h=0;h<r;h++)packed[i][h+r]=packed[i][h]+a;
		}
		prefix[i]=prefix[i-1]+packed[i][1];
		int last=min(m,i+w),l=b[i].l,r=b[last].r-1;
		fill(open[i]+l,open[i]+r+1,0);fill(urgent[i]+l,urgent[i]+r+1,0);
		for(int j=i;j<=last;j++){
			open[i][max(l,b[j].L)]|=1ULL<<(j-i);
			if(b[j].R<=r)urgent[i][b[j].R]|=1ULL<<(j-i);
		}
		for(int h=l+1;h<=r;h++){
			open[i][h]|=open[i][h-1];urgent[i][h]|=urgent[i][h-1];
		}
	}
	Real split=.27+.47*rng.real(),tol=spread*slack,fee=spread*penalty;
	Real rise[N],fall[N];
	for(int i=0;i<=m;i++){
		for(int j=max(1,i-w);j<=min(m+1,i+2*w+1);j++){
			Edge z=e[b[i].last][b[j].first];
			adj[i][j]=z.g-alpha*z.r-split*gain[i+1]-(1.-split)*gain[j];
		}
	}
	int mode=explore?0:rng(5);
	bool look=mode==4;
	int passes=explore?0:mode>=2?3:int(split>.53);
	for(int pass=0;pass<passes;pass++){
		fill(rise,rise+m+1,-spread);fill(fall,fall+m+1,-spread);
		for(int i=0;i<=m;i++)for(int j=max(1,i-w);j<=min(m+1,i+2*w+1);j++){
			if(i==j||i+1==j)continue;
			if(i&&j<=m&&(b[i].L+b[i].sz>b[j].R||b[i].R+b[i].sz<b[j].L||beforeMe[b[i].last][b[j].first]))continue;
			rise[i]=max(rise[i],adj[i][j]);fall[j-1]=max(fall[j-1],adj[i][j]);
		}
		for(int j=0;j<=m;j++)rise[j]=.33*(rise[j]-fall[j]);
		for(int i=0;i<=m;i++)for(int j=max(1,i-w);j<=min(m+1,i+2*w+1);j++)adj[i][j]+=rise[j-1]-rise[i];
	}
	for(int i=0;i<=m;i++){
		fill(good[i],good[i]+9,0);
		for(int j=max(1,i-w);j<=min(m+1,i+2*w+1);j++)
			if(adj[i][j]>=-1.6*tol||j==i+1)good[i][j>>6]|=1ULL<<(j&63);
	}
	Real noise=heat*spread;
	Real floor=0;int finish=0,win=0,num=1,used=0;
	buf[0][0]={0,0.,0.,0.,0,1,left,0};
	for(int t=1;t<=m;t++){
		Label *cur=buf[(t-1)&1],*nxt=buf[t&1];
		int cnt=0,keep=-1;++gen;
		for(int h=0;h<num;h++){
			if(!(h&511)&&now()>=end)goto done;
			Label &cur0=cur[h];M z=cur0.z;
			int x=cur0.x,q=cur0.q,shift=cur0.at;
			M can=open[q][shift]&~z,force=urgent[q][shift]&~z;
			if(force){if(force&(force-1))continue;can&=force;}
			else{
				M *g=good[x]+(q>>6);
				M mask=g[0]>>(q&63);
				if(q&63)mask|=g[1]<<(64-(q&63));
				can&=mask|1;
			}
			while(can){
				int h0=__builtin_ctzll(can),y=q+h0;can&=can-1;
				if((need[y]>>(63-h0))&~z)continue;
				int nt=shift+b[y].sz;
				if((urgent[q][nt-1]&~z)&~(1ULL<<h0))continue;
				Real val=cur0.v+adj[x][y];
				M delta=prefix[y-1]-prefix[q-1];
				for(M u=z&((1ULL<<h0)-1);u;){
					int d=__builtin_ctzll(u)&~7;
					delta-=packed[q+d][(u>>d)&255];u&=~(255ULL<<d);
				}
				val-=f*(LL(b[y].op)*U(delta)-LL(b[y].pr)*U(delta>>32));
				M mask=z|(1ULL<<h0);
				int step=__builtin_ctzll(~mask);mask>>=step;
				if(mask&&val<floor-tol)continue;
				Real rank=val-fee*__builtin_popcountll(mask&~(mask<<1));
				if(z&(1ULL<<(h0+1)))rank-=fee*1.15;
				Real tail=cur0.tail;
				int r=y+1+__builtin_ctzll(~(z>>(h0+1)));
				tail-=adj[y][r];
				if(h0){
					int l=q+63-__builtin_clzll(~z&((1ULL<<h0)-1));
					tail+=adj[l][r]-adj[l][y];
				}
				rank+=.10*(tail+max(-spread,adj[y][q+step]));
				if(mask&&!explore&&(heat||look)){
					const auto &u=b[q+step];
					rank-=(look?.21:.117)*spread*(nt-u.l)/(1+u.R-u.l);
				}
				if(look&&mask){
					int o=q+step;
					M avail=open[o][nt]&~mask,hard=urgent[o][nt]&~mask;
					if(hard){if(hard&(hard-1))continue;avail&=hard;}
					M *g=good[y]+(o>>6);
					M go=g[0]>>(o&63);
					if(o&63)go|=g[1]<<(64-(o&63));
					avail&=go|1|hard;
					Real top=-spread;
					if(!avail)continue;
					for(int i=0;i<5&&avail;i++){
						int k=__builtin_ctzll(avail);avail&=avail-1;
						if((need[o+k]>>(63-k))&~mask)continue;
						auto &bb=b[o+k];
						M u=prefix[o+k-1]-prefix[o-1];
						for(M v=mask&((1ULL<<k)-1);v;v&=v-1)u-=packed[o+__builtin_ctzll(v)][1];
						top=max(top,adj[y][o+k]-f*(LL(bb.op)*U(u)-LL(bb.pr)*U(u>>32)));
						if(top>=0)break;
					}
					rank+=.35*top;
				}
				if(!mask){
					rank=val+adj[y][t+1];
					if(rank>floor)floor=rank;
					rank+=1.e12;
				}
				U v=U(((mask^(0x27657d3e4e6d3db5ULL*U(y+1)))*0x9e3779b97f4a7c15ULL)>>48);
				int j;
				if(stamp[v]!=gen)stamp[v]=gen,slot[v]=j=cnt++;
				else {j=slot[v];if(nxt[j].rank>=rank)continue;}
				nxt[j]={mask,val,rank,tail,y,q+step,nt,(U(h)<<9)|U(y)};
			}
		}
		if(!cnt)break;
		num=min(cnt,width);
		if(num<cnt)nth_element(nxt,nxt+num,nxt+cnt,[](const Label &a,const Label &b){return a.rank>b.rank;});
		off[t]=used;
		for(int j=0;j<num;j++){
			// High bit marks closed prefixes.
			if(collect&&(Bank::at+505>=Bank::L||(!(j&255)&&now()>=end)))collect=false;
			if(collect){
				auto &p=b[nxt[j].x];
				Bank::add(a,p.l,p.r,nxt[j].link>>9,t,j,nxt[j].at,meet);
			}
			hist[used++]=nxt[j].link|(!nxt[j].z?1u<<31:0);
			if(!nxt[j].z&&nxt[j].v+adj[nxt[j].x][t+1]>=floor)keep=j;
		}
		if(keep>=0)win=keep,finish=t;
		if(noise){
			Real pick=-1e100;
			int sel=-1;
			for(int j=0;j<num;j++)if(!nxt[j].z&&nxt[j].x!=t){
				Real v=nxt[j].v+adj[nxt[j].x][t+1]-floor;
				Real h=v+noise*expo[rng()>>16];
				if(h>pick)sel=j,pick=h;
			}
			alt[t]=pick>0?sel:-1;
		}
	}
done:
	if(meet.val>best.val)record(meet);
	extra=s;
	if(!finish)return s;
	if(noise){
		for(int i=finish;i>0;--i){
			if(alt[i]<0||rng.real()>.205)continue;
			int x=alt[i],t=i;
			int at=b[t+1].l;
			while(t>0){
				U z=hist[off[t]+x];Block &piece=b[z&511];x=(z&0x7fffffff)>>9;
				at-=piece.sz;
				copy(a.begin()+piece.l,a.begin()+piece.r,extra.a.begin()+at);
				--t;
				if(!t||hist[off[t]+x]>>31)break;
			}
			i=t;
		}
		extra.evaluate();
#ifdef CHECK
		assert(extra.legal());
#endif
		if(!extra.legal())extra=s;
		record(extra);
	}
	State res=s;int at=b[finish+1].l;
	for(int i=finish;i;i--){
		U z=hist[off[i]+win];Block &block=b[z&511];win=(z&0x7fffffff)>>9;
		at-=block.sz;
		copy(a.begin()+block.l,a.begin()+block.r,res.a.begin()+at);
	}
	res.evaluate();
	if(!res.legal())return s;
	record(res);
	if(explore||(res.c<=B&&res.val>s.val))return res;
	if(res.c>B&&s.c<=B)splice(s,res);
	return s;
}

void focus(Real end){
	for(int it=0;now()<end;it++){
		int len=min(n,32+rng(min(145,radius*2+58)));
		int l=1+rng(n+1-len);
		if(it%3&&len<n){
			Real worst=1e80;
			for(int j=0;j<7;j++){
				int t=1+rng(n-1);
				auto z=e[best.a[t]][best.a[t+1]];
				Real merit=z.g-best.g*2e-6*z.r;
				if(merit<worst)worst=merit,l=clamp(t-rng(len-1),1,n+1-len);
			}
		}
		int width=96+rng(285);
		Real c=it%3?.14+.58*rng.real():0.;
		Real gap=.08+rng.real()*(.33+.35*clustered);
		run(best,end,16+rng(47),width,gap,.04+.135*rng.real(),c,max(1.,dualRate),false,l,l+len-1);
	}
}
void search(Real end){
	for(int i=0;now()<end;i++){
		Real c=i%3?.16+.63*rng.real():0.;
		int w=12+rng(51);
		Real mult=rng(6)?max(1.,dualRate*(.76+.48*rng.real())):1.;
		int width=i%8==7?1300:112+rng(326);
		Real gap=.067+.033*clustered+(.29+.17*clustered)*rng.real();
		run(best,end,w,width,gap,.045+.177*rng.real(),c,mult);
	}
}
void pilot(Real end){
	State x=best;
	constexpr int period=3;
	for(int i=0;now()<end;i++){
		if(i%period==0)x=best;
		heat=i%period==0?.06+.18*rng.real():0.;
		Real c=i%3?.10+.66*rng.real():0.;
		int w=14+rng(49),width=104+rng(232);
		Real gap=.08+.06*clustered+(.29+.21*clustered)*rng.real();
		State y=run(x,end,w,width,gap,.048+.16*rng.real(),c,1.);
		x=heat?extra:y;
		splice(best,x);
	}
	heat=0;
}
void resource(Real end){
	State x=best,low=cheap,high;
	// Search log prices for a feasible budget.
	Real a=1,b=1e8;
	for(int it=0;now()<end;it++){
		int d=10+rng(16)+(it%4==0?10:0);
		int width=it%6==5?421:110;
		Real c=(it%3?0.:.15+.45*rng.real());
		Real lam=dualRate;
		State y=run(x,end,d,width,1.e40,.03,c,lam,true);

		if(y.c>B){
			high=y;
			splice(low,high);splice(best,high);
		}else{
			low=y;
			if(high.g)splice(low,high);
		}
		if(y.c>B)a=lam;else b=lam;
		if(lam<=1&&y.c<=B&&it>=5)break;
		if(b>=1e8)dualRate=min(1e8,lam*1.92);
		else if(a==1&&b<1.03)dualRate=1;
		else dualRate=sqrt(a*b);
		if(b<a*1.02||it%13==12){
			a=max(1.,dualRate*.73);b=dualRate*1.42;x=best;
		}else x=y;
	}
}

}
// Banded minimum-cost repair by subset DP.
namespace CostRepair {
using Mask = unsigned;
bool band(const State &seed, int w, Real until) {
	if(now()>=until)return false;
	w=min(w,n-1);
	const int S=1<<w, rings=w+2;
	const auto &a=seed.a;
	const LL INF=1LL<<60;
	vector<LL> dp(rings*S,INF);
	vector<Mask> from((n+2)*S);
	vector<int> toks(S);
	vector<unsigned char> pop(S);
	for(int z=1;z<S;z++)pop[z]=pop[z>>1]+(z&1);
	dp[S]=0;
	int prefix=0;
	for(int i=1;i<=n;i++){
		if(now()>=until)return false;
		int len=min(w,n-i);
		unsigned need[24]={},avail[24]={};
		for(int d=0;d<=len;d++){
			int y=a[i+d];
			for(int j=0;j<d;j++)if(beforeMe[y][a[i+j]])need[d]|=1u<<j;
			for(int p=0;p<=len;p++)if(lo[y]<=i+p&&i+p<=hi[y])avail[p]|=1u<<d;
		}
		LL *row=dp.data()+(i%rings)*S;
		for(int z=1;z<(1<<len);z++)toks[z]=toks[z&(z-1)]+O[a[i+1+__builtin_ctz(z)]];
		for(unsigned z=0;z<(1u<<len);z++){
			if(row[z]==INF)continue;
			LL tok=prefix+toks[z],cur=row[z];
			Mask done=z<<1,choices=avail[pop[z]]&~done;
			if(choices&1u){
				int step=1+__builtin_ctz(~z);
				unsigned nz=z>>step;
				LL &v=dp[((i+step)%rings)*S+nz];
				LL c=cur+tok*P[a[i]];
				if(c<v){v=c;from[(i+step)*S+nz]=i*S+z;}
			}
			choices&=~1u;
			while(choices){
				int d=__builtin_ctz(choices);
				choices&=choices-1;
				if(need[d]&~done)continue;
				unsigned nz=z|(1u<<(d-1));
				LL c=cur+tok*P[a[i+d]];
				if(c<row[nz]){row[nz]=c;from[i*S+nz]=i*S+z;}
			}
		}
		fill(row,row+S,INF);
		prefix+=O[a[i]];
	}
	LL result=dp[((n+1)%rings)*S]+base;
	if(result>=cheap.c)return true;
	State sol;
	unsigned cur=(n+1)*S;
	for(int t=n;t>=1;t--){
		unsigned last=from[cur];int i=last>>w;
		int id=(cur>>w)==unsigned(i)?i+1+__builtin_ctz(cur^last):i;
		sol.a[t]=a[id];cur=last;
	}
	sol.evaluate();
	assert(sol.legal()&&sol.c==result);
	record(sol);
	return true;
}
void run(Real until){
	for(int w:{8,11,13,15,16}){
		if(have()||now()>=until)break;
		int k=min(w,n-1);
		if(!band(cheap,k,until)||k==n-1)break;
		if(!have()&&now()<until)path.descend(cheap,0,until,6,6);
	}
}
}

// Contract preferred links and project onto the DAG.
namespace Structure {
struct Peak {
	Real first=-1e30,second=-1e30;
	int at=0;
	void put(Real v,int j){
		if(v>first){second=first;first=v;at=j;}
		else if(v>second)second=v;
	}
	Real alt(int j)const{return at==j?second:first;}
};
struct Link {Real w;int x,y;};
struct Group {
	int tail,len,lo,hi;
	Real target;
	bitset<N> members,before,after;
};
Group group[N];
int parent[N],nxt[N],pr[N];
Real target[N];
State project(bool rev,Real follow){
	int cnt[N]={},deg[N],cand[N],k=0;
	auto due=[&](int i){return rev?n+1-lo[i]:hi[i];};
	State st;
	for(int i=1;i<=n;i++){
		cnt[due(i)]++;
		deg[i]=(int)(rev?suc[i]:pre[i]).size();
		if(!deg[i])cand[k++]=i;
	}
	int prev=0;
	for(int t=1;t<=n;t++){
		int r=t,p=cnt[r];
		while(r<n&&p<r-t+1){r++;p+=cnt[r];}
		int id=-1; Real bestKey=1e90;
		for(int j=0;j<k;j++){
			int x=cand[j];
			if(due(x)>r||(rev?n+1-hi[x]:lo[x])>t)continue;
			Real key=rev?-pr[x]:pr[x];
			if(follow&&prev)key-=follow*(rev?W[x][prev]:W[prev][x]);
			if(key<bestKey)id=j,bestKey=key;
		}
		if(id<0)return st;
		prev=cand[id];cand[id]=cand[--k];--cnt[due(prev)];
		st.a[rev?n+1-t:t]=prev;
		for(int y:(rev?pre[prev]:suc[prev]))if(!--deg[y])cand[k++]=y;
	}
	st.evaluate();record(st);return st;
}
void contract(int x,int y){
	int a=parent[x];
	if(nxt[x]||parent[y]!=y||a==y)return;
	Group &p=group[a],&q=group[y];
	int l=max(p.lo,q.lo-p.len), r=min(p.hi,q.hi-p.len);
	if(l>r||q.after[a]||(p.after&q.before).any())return;
	auto members=p.members|q.members;
	auto in=(p.before|q.before)&~members,out=(p.after|q.after)&~members;
	l=max(l,1+(int)in.count());r=min(r,n+1-p.len-q.len-(int)out.count());
	if(l>r)return;
	p.before=in;p.after=out;p.members=members;
	for(int t=y;t;t=nxt[t])parent[t]=a;
	in|=members;out|=members;
	for(int i=1;i<=n;i++)if(parent[i]==i&&i!=a){
		if(in[i])group[i].after|=out;
		if(out[i])group[i].before|=in;
	}
	p.target+=q.target;p.lo=l;p.hi=r;p.len+=q.len;p.tail=q.tail;nxt[x]=y;
}
Real chainSeed(int kind,Real weight,Real costWeight,Real prior,int rounds=1){
	Peak row[N],col[N];
	vector<Link> links;links.reserve(n*10);
	auto utility=[&](int x,int y){
		Real v=W[x][y];
		if(kind==1)v=e[x][y].g;
		if(kind==2)v=-100.*e[x][y].r;
		return v-prior*spread*abs(target[x]+1-target[y])/n;
	};
	for(int x=1;x<=n;x++){
		Group &p=group[x];
		p.members.reset();p.members.set(x);p.before=beforeMe[x];p.after=afterMe[x];
		p.lo=lo[x];p.hi=hi[x];p.tail=parent[x]=x;p.len=1;nxt[x]=0;
		p.target=target[x]*(1.-costWeight)+costWeight*rankCost[x];
	}
	Real signals=0;
	for(int it=0;it<rounds;it++){
	  if(it){fill(row,row+n+1,Peak{});fill(col,col+n+1,Peak{});links.clear();}
	  for(int x=1;x<=n;x++)if(!nxt[x]){
		Group &p=group[parent[x]];
		for(int y=1;y<=n;y++){
			if(it){
				if(parent[y]!=y||parent[x]==y)continue;
				Group &q=group[y];
				int l=max(p.lo,q.lo-p.len), r=min(p.hi,q.hi-p.len);
				if(l>r||q.after[parent[x]]||(p.after&q.before).any())continue;
			}
			if(x==y||beforeMe[x][y]||hi[x]<lo[y]-1||lo[x]>=hi[y] ||
				(afterMe[x]&beforeMe[y]).any())continue;
			Real v=utility(x,y);row[x].put(v,y);col[y].put(v,x);
		}
	}
	for(int i=1;i<=n;i++)if(!nxt[i]){
		if(it==0)signals+=min(spread,max(0.,row[i].first-row[i].second));
		for(int j=1;j<=n;j++){
			if(parent[j]!=j)continue;
			if(row[i].at!=j&&col[j].at!=i)continue;
			Real v=utility(i,j),a=row[i].alt(j),b=col[j].alt(i);
			Real diff=(v-a)+(v-b);
			if(it+1==rounds||diff>(it==0?1.7:.9)*spread)
				links.push_back({weight*v+diff,i,j});
		}
	}
	sort(links.begin(),links.end(),[](Link a,Link b){return a.w>b.w;});
	for(auto z:links)contract(z.x,z.y);
	}
	int count=0,last=0;
	bitset<N> done;
	while(count<n){
		Real bv=1e100;int pick=0;
		for(int i=1;i<=n;i++)if(parent[i]==i&&!done[i]){
			Group &p=group[i];if((p.before&~done).any())continue;
			Real waiting=max(0,p.lo-count-1);
			Real key=.63*(p.target/p.len-.5*(p.len-1))+.37*p.hi+waiting*3;
			if(last)key-=.03*n*W[last][i]/spread;
			if(key<bv)bv=key,pick=i;
		}
		if(!pick)return 0;
		done|=group[pick].members;
		for(int i=pick;i;i=nxt[i])pr[i]=++count,last=i;
	}
	project(false,0);project(true,0);
	project(false,.025*n/spread);project(true,.025*n/spread);
	return signals/(n*spread);
}
void seed(Real until){
	int sorted[N];
	iota(sorted,sorted+n,1);
	for(int i=1;i<=n;i++)pr[i]=i;
	project(false,0);project(true,0);
	for(int i=1;i<=n;i++)target[i]=.5*(lo[i]+hi[i]);
	sort(sorted,sorted+n,[](int i,int j){return target[i]<target[j];});
	for(int i=0;i<n;i++)pr[sorted[i]]=i+1;
	project(false,0);project(true,0);
	int hist[N]={},mode=0;
	for(int i=1;i<=n;i++)if(rawL[i]>1&&rawH[i]<n){
		int w=rawH[i]-rawL[i];++hist[w];
		if(hist[w]>hist[mode])mode=w;
	}
	for(int i=1;i<=n;i++){
		target[i]=.5*(rawL[i]+rawH[i]);
		if(hist[mode]>n/12){
			if(rawL[i]==1&&rawH[i]<n)target[i]=max(1.,rawH[i]-.5*mode);
			if(rawH[i]==n&&rawL[i]>1)target[i]=min(Real(n),rawL[i]+.5*mode);
		}
	}
	sort(sorted,sorted+n,[](int i,int j){return target[i]<target[j];});
	for(int i=0;i<n;i++)pr[sorted[i]]=i+1;
	project(false,0);project(true,0);
	for(int i=1;i<=n;i++)target[i]=.5*(lo[i]+hi[i]);
	if(now()>=until)return;
	Real signal=chainSeed(0,.35,.15,.36);
	#ifdef DIAG
	fprintf(stderr,"signal=%.4f\n",signal);
	#endif
	if(now()<until&&rng.real()<sig((signal-.16)*32))chainSeed(0,.04,.0,.22,6);
	if(now()<until&&(n<210||rng.real()<sig((signal-.17)*32)))chainSeed(0,.03,.0,1.56);
	if(now()<until&&rng.real()<sig((signal-.24)*26))chainSeed(1,.3,.03,.52);
	if(now()<until&&rng.real()<sig((signal-.24)*26))chainSeed(2,.3,.03,.52);
}
}

void output(){
	State s=have()?best:cheap;
	s.evaluate();
	if(!s.legal()||s.c>B){
		s=reserveRoute.val>-1e50?reserveRoute:cheap;
		s.evaluate();
	}
	#ifdef DIAG
	fprintf(stderr,"final cost/B=%.10f g=%d r=%d valid=%d\n",s.c*invB,s.g,s.r,int(s.legal()&&s.c<=B));
	#endif
	for(int i=1;i<=n;i++)printf("%d%c",s.a[i],i==n?'\n':' ');
}
// With a fixed subset, prefix output is independent of its ordering.
void budgetDP(){
	if(n>24||now()>.5*limit)return;
	U size=1u<<n,req[25]={},allowed[25]={};
	vector<LL> dp(size,B+1);
	int left[4096]={},right[4096]={};
	for(int t=1;t<4096;t++){
		int j=1+__builtin_ctz(t);
		left[t]=left[t&(t-1)]+O[j];
		right[t]=right[t&(t-1)]+O[12+j];
	}
	vector<unsigned char> last(size,0);
	dp[0]=base;
	for(int i=1;i<=n;i++){
		for(int y:pre[i])req[i]|=1u<<(y-1);
		for(int t=lo[i];t<=hi[i];t++)allowed[t]|=1u<<(i-1);
	}
	for(U s=0;s+1<size;s++){
		if((s&65535)==0&&now()>.82*limit)return;
		LL tok=left[s&4095]+right[s>>12];
		if(dp[s]>B)continue;
		U opt=allowed[1+__builtin_popcount(s)]&~s;
		while(opt){
			U bit=opt&-opt;opt-=bit;int x=1+__builtin_ctz(bit);
			if(req[x]&~s)continue;
			U ns=s|bit;LL v=dp[s]+tok*P[x];
			if(v<dp[ns])dp[ns]=v,last[ns]=(unsigned char)x;
		}
	}
	if(dp.back()>B)return;
	State a;U mask=size-1;
	for(int i=n;i>=1;i--){
		int x=last[mask];a.a[i]=x;mask^=1u<<(x-1);
	}
	a.evaluate();record(a);
}

// Construct topological prefixes with a beam.
namespace Frontier {
using U64=uint64_t;
const int H=640, T=1<<16;
struct Bits {
	U64 w[8]={};
	void set(int x){w[x>>6]|=1ULL<<(x&63);}
	void reset(int x){w[x>>6]&=~(1ULL<<(x&63));}
	bool none()const{U64 a=0;for(auto u:w)a|=u;return !a;}
	void reset(){for(auto &u:w)u=0;}
	Bits operator&(const Bits &b)const{Bits c;for(int i=0;i<8;i++)c.w[i]=w[i]&b.w[i];return c;}
};
struct Label {
	Bits unused,free;
	U64 hash;
	Real v;
	int tail;
};
struct Option {
	Real val;
	U64 hash;
	int prev,y;
	bool operator<(const Option &z)const{return val>z.val;}
};
U64 key[N];
int ord[N],idx[N],parent[N][H],picked[N][H],seen[T],entry[T],serial;
Bits pred[N],released[N];
Label buf[2][H];
Option opts[H*12];
Real arc[N][N],prior[N][N];
void run(int width,Real end,int mode){
	for(int i=1;i<=n;i++)released[i].reset();
	for(int i=1;i<=n;i++)ord[i]=i,key[i]=uint64_t(rng())<<32|rng();
	sort(ord+1,ord+n+1,[](int i,int j){return hi[i]<hi[j];});
	Label &s=buf[0][0];s={};
	for(int i=1;i<=n;i++)idx[ord[i]]=i;
	Bits step[N],back[N];
	if(mode==3)for(int x=1;x<=n;x++)for(int y=1;y<=n;y++)
		if(arc[x][y]>.62)step[x].set(idx[y]),back[y].set(idx[x]);
	for(int i=1;i<=n;i++){
		int x=ord[i];s.unused.set(i);
		pred[x].reset();
		for(int p:pre[x])pred[x].set(idx[p]);
		if(!pre[x].size())s.free.set(i);
		for(int t=lo[x];t<=n;t++)released[t].set(i);
	}
	int size=1;
	for(int t=1;t<=n;t++){
		if((t&3)==0&&now()>end)return;
		Label *a=buf[(t-1)&1],*b=buf[t&1];
		++serial;int cnt=0;
		for(int h=0;h<size;h++){
			Label &cur=a[h];int x=cur.tail;
			Bits cand=cur.free&released[t];
			Bits sole;
			int lost=0;
			if(mode==3&&x){
				Bits strong=step[x]&cur.unused;
				Bits promising=cand&strong;
				if(!promising.none())cand=promising;
				if(strong.none())lost--;
				for(int p=0;p<=n/64;p++){
					U64 u=strong.w[p];
					while(u){
						int q=64*p+__builtin_ctzll(u);u&=u-1;
						if((back[ord[q]]&cur.unused).none())sole.set(q),lost++;
					}
				}
			}
			int need=0,cap=n;
			bool ready=false;
			for(int k=0;k<=n/64&&!ready;k++){
				U64 bits=cur.unused.w[k];
				while(bits){
					int j=64*k+__builtin_ctzll(bits);bits&=bits-1;
					int r=hi[ord[j]];
					if(r<=t+need){cap=(r==t+need?j:0);ready=true;break;}
					if(r>t+15){ready=true;break;}
					++need;
				}
			}
			if(!cap)continue;
			Real top[N];int dest[N],num=0;
			int lim=(t==1?n:6);
			const Real *row=arc[x],*v=prior[t];
			for(int k=0;k<=cap/64;k++){
			  U64 bits=cand.w[k];
			  while(bits){
				int j=64*k+__builtin_ctzll(bits);bits&=bits-1;
				if(j>cap)break;
				int y=ord[j];
				if(hi[y]<t)continue;
				Real z=row[y]+v[y];
				if(mode==3){
					int h=lost-int((sole.w[k]>>(j&63))&1);
					Bits source=back[y]&cur.unused;
					if(source.none()&&(!x||row[y]<.62))h--;
					if(row[y]<.62&&num==lim&&z-.54*h<=top[lim-1])continue;
					for(int p=0;p<=n/64;p++){
						U64 u=source.w[p];
						while(u){
							int q=ord[64*p+__builtin_ctzll(u)];u&=u-1;
							Bits left=step[q]&cur.unused;left.reset(j);
							if(left.none()&&hi[q]<n)h++;
						}
					}
					z-=.54*h;
					if(t<n&&(step[y]&cur.unused).none()&&hi[y]==n)z-=.45;
				}
				int p=num;
				if(num==lim&&z<=top[lim-1])continue;
				if(num<lim)num++;
				else p--;
				while(p&&z>top[p-1]){
					top[p]=top[p-1];dest[p]=dest[p-1];--p;
				}
				top[p]=z;dest[p]=y;
			  }
			}
			for(int j=0;j<num;j++){
				int y=dest[j];U64 hash=cur.hash^key[y];
				U64 label=hash+key[y]*0x123fd72a835dbad5ULL;
				U slot=U(label>>48);
				Real z=cur.v+top[j];
				if(seen[slot]==serial){
					Option &other=opts[entry[slot]];
					if(hash==other.hash&&y==other.y){
						if(z>other.val)other.val=z,other.prev=h;
						continue;
					}
				}
				seen[slot]=serial;entry[slot]=cnt;
				opts[cnt++]={z,hash,h,y};
			}
		}
		if(!cnt)return;
		size=min(cnt,width);
		if(cnt>size)nth_element(opts,opts+size,opts+cnt);
		for(int h=0;h<size;h++){
			Option o=opts[h];int y=o.y,i=idx[y];
			Label &l=b[h];l=a[o.prev];
			l.unused.reset(i);l.free.reset(i);
			l.hash=o.hash;l.v=o.val;l.tail=y;
			for(int z:suc[y])if((l.unused&pred[z]).none())l.free.set(idx[z]);
			parent[t][h]=o.prev;picked[t][h]=y;
		}
	}
	for(int j=0;j<size;j++){
		State z;
		for(int t=n,h=j;t;t--){
			z.a[t]=picked[t][h];h=parent[t][h];
		}
		z.evaluate();
		if(z.legal()){
			record(z);
			Real val=z.val-1.5*(z.c-B)*invB;
			if(z.c>B&&val>quality)hope=z,quality=val;
		}
	}

}
// Look for signal in the joint gain/risk distribution.
void infer(Real end){
	if(n<36||now()>=end)return;
	const int K=100;
	static int c[K+1][K+1],a[K+1][K+1];
	static unsigned char valid[N][N];
	int nc=0;
	for(int x=1;x<=n;x++)for(int y=1;y<=n;y++)if(x!=y){
		Edge v=e[x][y];
		int i=min(K,v.g/(100000/K)+1),j=min(K,v.r/(1000/K)+1);
		bool ok=hi[x]+1>=lo[y]&&hi[y]>lo[x]&&!beforeMe[x][y] &&
			   !(afterMe[x]&beforeMe[y]).any();
		++c[i][j];a[i][j]+=ok;nc+=ok;valid[x][y]=ok;
	}
	Real p=Real(nc)/(n*(n-1));
	if(p>=1)return;
	for(int i=1;i<=K;i++)for(int j=1;j<=K;j++){
		c[i][j]+=c[i-1][j]+c[i][j-1]-c[i-1][j-1];
		a[i][j]+=a[i-1][j]+a[i][j-1]-a[i-1][j-1];
	}
	int l0=0,r0=0,b0=0,t0=0,count=0;
	Real peak=0;
	for(int pass=0;pass<2;pass++){
	  int f=pass?1:4;
	  int L=l0,R=r0,M=b0,T=t0;
	  for(int l=pass?max(0,L-5):0;l<(pass?min(K,L+6):K);l+=f)
	  for(int r=pass?max(l+1,R-5):l+f;r<=(pass?min(K,R+5):K);r+=f)
	  for(int b=pass?max(0,M-5):0;b<(pass?min(K,M+6):K);b+=f)
	  for(int t=pass?max(b+1,T-5):b+f;t<=(pass?min(K,T+5):K);t+=f){
		int h=a[r][t]-a[l][t]-a[r][b]+a[l][b];
		if(h<n*.32||h>n*22)continue;
		int m=c[r][t]-c[l][t]-c[r][b]+c[l][b];
		Real d=h-m*p;
		if(d<=0)continue;
		Real z=d*d/(m*p*(1-p)+1);
		if(z>peak)peak=z,l0=l,r0=r,b0=b,t0=t,count=h;
	  }
	}
	#ifdef DIAG
	fprintf(stderr,"pairs=%.4f peak=%.2f\n",p,peak);
	#endif
	if(!count)return;
	Real cert=sig((peak-38)*.19)*sig((.97-p)*26);
	end=now()+max(0.,end-now())*(.012+.988*cert);
	Real keyCost=0,key2=0,center2=0;
	for(int i=1;i<=n;i++){
		Real x=rankCost[i]-.5*(n+1),y=.5*(lo[i]+hi[i]-n-1);
		keyCost+=x*y;key2+=x*x;center2+=y*y;
	}
	Real corr=max(0.,keyCost/sqrt(key2*center2+1));
	int win=0,ll[N],rr[N];
	for(int x=1;x<=n;x++)win=max(win,rawH[x]-rawL[x]);
	Real avw=0;
	for(int x=1;x<=n;x++)avw+=rawH[x]-rawL[x];
	int cap=int(max(.52*win,1.53*n*(1.-sqrt(max(0.,1.-4.*avw/(3*n*n))))))+2;
	for(int x=1;x<=n;x++){
		ll[x]=lo[x],rr[x]=hi[x];
		lo[x]=max(lo[x],rawH[x]-cap);hi[x]=min(hi[x],rawL[x]+cap);
	}
	for(int i=1;i<=n;i++)for(int y:suc[topo[i]])lo[y]=max(lo[y],lo[topo[i]]+1);
	for(int i=n;i>=1;i--)for(int y:pre[topo[i]])hi[y]=min(hi[y],hi[topo[i]]-1);
	for(int x=1;x<=n;x++)if(hi[x]<lo[x]){
		for(int i=1;i<=n;i++)lo[i]=ll[i],hi[i]=rr[i];
		break;
	}
	int ni[N]={},no[N]={};Real av=0;
	for(int x=1;x<=n;x++)for(int y=1;y<=n;y++){
		Edge v=e[x][y];
		int i=min(K,v.g/(100000/K)+1),j=min(K,v.r/(1000/K)+1);
		if(i>l0-1&&i<=r0+1&&j>b0-1&&j<=t0+1&&valid[x][y]&&hi[x]+1>=lo[y]&&hi[y]>lo[x]){
			++ni[y];++no[x];av+=W[x][y];arc[x][y]=1;
		}else arc[x][y]=0;
	}
	av/=max(1,accumulate(ni+1,ni+n+1,0));
	for(int i=1;i<=n;i++)arc[0][i]=(ni[i]?0.:.87);
	for(int x=1;x<=n;x++)for(int y=1;y<=n;y++){
		Real v=(W[x][y]-av)/spread;
		if(arc[x][y])arc[x][y]=1+.009*v+.015*(1./ni[y]+1./no[x]);
		else arc[x][y]=max(-.38,min(.45,.095*v));
	}
	for(int t=1;t<=n;t++)for(int x=1;x<=n;x++){
		Real d=(2.*t-lo[x]-hi[x])/(hi[x]-lo[x]+3);
		Real z=Real(t-rankCost[x])/n;
		prior[t][x]=-.004*d*d-min(5.,.036/(1.006-corr))*z*z;
	}
	if(now()<end)run(254,min(end,now()+.15),3);
	if(now()+.009<end){
		mirror();
		for(int x=1;x<=n;x++){
			arc[0][x]=no[x]?0.:.87;
			for(int y=1;y<x;y++)swap(arc[x][y],arc[y][x]);
			for(int t=1;t<=n/2;t++)swap(prior[t][x],prior[n+1-t][x]);
		}
		run(227,end,3);
		mirror();
	}
	for(int x=1;x<=n;x++)lo[x]=ll[x],hi[x]=rr[x];
}
void seed(Real until){
	if(n<28||now()>=until)return;
	Real mean=0,peak=0,second=0,sd=0;
	for(int x=1;x<=n;x++){
		Real u=0,v=0;
		Real a=-1e30,b=-1e30;
		for(int y=1;y<=n;y++)if(x!=y){
			Real z=W[x][y];
			u+=z;v+=z*z;
			if(z>a)b=a,a=z;else if(z>b)b=z;
		}
		u/=(n-1);mean+=u;peak+=a;second+=b;sd+=max(0.,v/(n-1)-u*u);
	}
	mean/=n;peak/=n;second/=n;sd=max(1.,sqrt(sd/n));
	Real strength=(peak-mean)/sd;
	Real power=1-(1-sig((strength-2.8)*8))*(1-sig(((peak-second)/sd-.52)*10));
	#ifdef DIAG
	fprintf(stderr,"strength=%.3f gap=%.3f\n",strength,(peak-second)/sd);
	#endif
	until=now()+max(0.,until-now())*(.025+.975*power);
	Real bound=min(peak,mean+max(2.4*sd,.66*(peak-mean)));
	int inD[N]={},outD[N]={},uniqI[N]={},uniqO[N]={};
	for(int x=1;x<=n;x++)for(int y=1;y<=n;y++){
		if(x==y||beforeMe[x][y]||hi[x]<lo[y]-1||lo[x]>=hi[y] ||
			(afterMe[x]&beforeMe[y]).any())continue;
		if(W[x][y]>=bound)inD[y]++,outD[x]++,uniqI[y]=x,uniqO[x]=y;
	}
	for(int i=1;i<=n;i++)arc[0][i]=inD[i]?0.:strength*.67;

	for(int mode=0;mode<3&&now()<until;mode++){
		for(int x=1;x<=n;x++)for(int y=1;y<=n;y++){
			Real w=(mode==1?W[x][y]:min(bound,W[x][y]));
			arc[x][y]=(w-mean)/sd;
			if(mode==0&&W[x][y]>=bound){
				if(inD[y]==1&&uniqI[y]==x)arc[x][y]+=.35;
				if(outD[x]==1&&uniqO[x]==y)arc[x][y]+=.35;
			}
		}
		for(int t=1;t<=n;t++)for(int x=1;x<=n;x++){
			Real diff=(2.*t-lo[x]-hi[x])/(hi[x]-lo[x]+3);
			Real diffCost=Real(rankCost[x]-t)/n;
			prior[t][x]=-(mode==0?.095:(mode==1?.17:.016))*diff*diff-
				(mode==1?.56:.005)*diffCost*diffCost;
		}
		run(8+int(power*(mode==0?216:120)),until,mode);

	}
}
}

// Diagnostics go only to stderr.
void stage(const char *s){
	static Real prev=0;
	int u=Q+100000*(n-1);
	Real f=have()?100*(u?Real(best.g)/u:1.)*exp(-best.c*invB-best.r*2e-6):0;
	#ifdef DIAG
	#ifdef DIAG
	fprintf(stderr,"%s t=%.3f points=%.7f gain=%.7f\n",s,now(),f,f-prev);
	#endif
	#endif
	prev=f;
}
void solve(){
	readData();
	#ifdef DIAG
	fprintf(stderr,"n=%d M=%d centers rec=.35 role=1.50 radius=15 pin=.038 sharp=.33 tight=.995 signal=.16/.17/.24 peak=38 pairs=.97 strength=2.8 gap=.52\n",n,m);
	#endif
	Real meanWidth=0;
	for(int i=1;i<=n;i++)meanWidth+=hi[i]-lo[i];
	#ifdef DIAG
	fprintf(stderr,"mean_width=%.3f density=%.5f\n",meanWidth/n,Real(m)/max(1,n*(n-1)));
	#endif
	if(n<=10){enumerate(1,base,0,0);return;}
	for(int i=0;i<65536;i++)expo[i]=-log((i+.5)/65536);
	int a[N];iota(a,a+n,1);
	sort(a,a+n,[](int x,int y){return O[x]*P[y]<O[y]*P[x];});
	for(int i=0;i<n;i++)rankCost[a[i]]=i+1;
	vector<State> init;
	for(int i=0;i<=2;i++)for(bool rev:{false,true})init.push_back(construct(i,rev));
	bool fixed=true;
	for(int i=1;i<=n;i++)if(hi[i]!=lo[i])fixed=false;
	if(fixed)return;
	if(!Q){
		bool zero=true;
		for(int i=1;i<=n;i++)for(int j=1;j<=n;j++)if(e[i][j].g)zero=false;
		if(zero&&have())return;
	}
	makeLists(have()?best:cheap);
	for(int i=3;i<=4;i++)for(bool rev:{false,true})init.push_back(construct(i,rev));
	stage("construct");
	Structure::seed(min(limit*.14,now()+.065));
	stage("structure");
	mirror();
	for(int j=0;j<=4;j++)construct(j,false,j<3?.075:.28);
	Structure::seed(min(limit*.19,now()+.048));
	mirror();
	stage("mirror_seed");
	Frontier::infer(min(limit*.29,now()+.335));
	Frontier::seed(min(limit*.32, now()+.19));
	stage("frontier");
	path.init(cheap);
	Real width=0;
	for(int i=1;i<=n;i++){
		int x=cheap.a[i],l=lo[x],r=hi[x];
		for(int y:pre[x])l=max(l,path.pos[y]+1);
		for(int y:suc[x])r=min(r,path.pos[y]-1);
		width+=r-l;
	}
	radius=min(n,max(5,int(width*.6/n)+2));
	if(!have()||cheap.c>.94*B)path.descend(cheap,0,.06*limit,20,5);
	if(!have())budgetDP();
	if(!have()){
		for(auto &s:init)if(!have())path.descend(s,0,.1*limit,8,4);
		if(!have()) CostRepair::run(.62*limit);
		while(!have()&&now()<limit){
			Real amp=max(1.,Real(cheap.g)/n);
			path.anneal(cheap,min(limit,now()+limit*.05),amp*.14,amp*.00001,1,0,true);
			if(!have())path.descend(cheap,0,limit,15,8);
		}
	}
	if(!have())return;
	path.descend(best,1,.075*limit,5);
	makeLists(best);
	stage("descent");
	Real rec=0,rs=0,gs=0,pin=0,sharp=0;
	for(int x=1;x<=n;x++){
		int y=nearEdge[0][x][0];Real u=0,v=0,r=0,g=0,avg=0;
		for(int j=1;j<=n;j++){
			if(j!=y)avg+=W[y][j];
			if(j==x)continue;
			auto z=e[x][j];u+=z.r;v+=z.g;r+=Real(z.r)*z.r;g+=Real(z.g)*z.g;
		}
		rec+=W[y][x]-avg/(n-1);
		rs+=r-u*u/(n-1);gs+=g-v*v/(n-1);
		pin+=lo[x]==hi[x];
		sharp+=nearEdge[0][best.a[x-1]][0]==best.a[x];
	}
	rec/=n*spread;pin/=n;sharp/=n;
	rs*=pow(best.g*2e-6,2);
	Real risk=rs/(rs+gs+1);
	clustered=sig((rec-.35)*6);
	useRoles=sig((rec-1.5)*3);
	profiles();
	bool exact=true;
	for(int x=1;x<=n;x++)if(lo[x]!=1||hi[x]!=n||O[x]*P[1]!=O[1]*P[x])exact=false;
	for(int d=0;d<2;d++){
		Assignment::run(exact?limit*(d?.97:.48):min(.31*limit,now()+.029),exact);
		stage(d?"assignment_rev":"assignment");mirror();
	}
	Real confined=1-(1-sig((15-radius)*.18))*(1-sig((pin-.038)*90))*(1-sig((sharp-.33)*22));
	auto boundary=[](){return sig((best.c*invB-.995)*650);};
	Real tight=boundary(),sz=sig((n-185)*.019);
	Real dt=.14+.078*sz+.20*clustered+.055*confined+.026*risk+.14*tight;
	Real h=spread*(.47+.20*sig((60-radius)*.12)+.24*sig((20-radius)*.28));
	Real low=spread*.016;
	regulate=(1-clustered)*(1-tight)*sig((n-60)*.07);
	#ifdef DIAG
	fprintf(stderr,"features radius=%d rec=%.3f pin=%.3f sharp=%.3f spread=%.1f cluster=%.3f tight=%.3f risk=%.3f constrained=%.3f warm=%.3f\n",radius,rec,pin,sharp,spread,clustered,tight,risk,confined,dt);
	#endif
	if(exact)return;
	Real stop=min(.65*limit,max(now()+.035,limit*(dt+.04)));
	Sweep::resource(now()+(stop-now())*(.004+.62*tight));
	stage("budget");
	path.anneal(best,stop,h,low*2.25);
	if(hope.val>best.val&&hope.c<1.08*B)
		path.descend(hope,1,min(limit,now()+.022),8,5);
	stage("anneal");
	Real reward[2]={1,1},start=now();
	for(int i=0;i<8;i++){
		Real end=start+(.996*limit-start)*(i+1)/8;
		mirror();
		Real t=now(),dur=end-t;
		if(dur<=0)continue;
		tight=boundary();
		Real p=.057+.145*confined+.58*tight+.045*risk+.11*clustered;
		Real split=.77*p+.23*reward[0]/(reward[0]+reward[1]);
		Real mid=t+dur*split;
		Real z=best.val;
		Real sub=t+(mid-t)*(.33+.16*clustered+.05*confined-.24*tight);
		while(now()<sub){
			int w=min(n,25+rng(min(120,radius+25))),a=1+rng(n-w+1);
			Real f=i%3==2?.4+.44*rng.real():.21+.42*rng.real();
			path.anneal(best,min(sub,now()+w*(i%3==2?.000135:.000066)),h*f,low,a,a+w-1);
		}
		Sweep::resource(now()+max(0.,mid-now())*(.0002+.85*tight));
		if(!(i&1))Elite::search(min(mid,now()+.0018));
		Sweep::focus(mid);
		Real field=best.val;
		Real q=clamp(.28+.32*confined+.10*risk+.26*tight-.10*clustered,.20,.84);
		// Leave early passes uncached while the route is changing quickly.
		Bank::active=n>=55&&i>=2;
		Sweep::search(mid+(end-mid)*q);
		Sweep::pilot(end);
		Bank::active=false;
		Real pay[2]={field-z,best.val-field};
		for(int j=0;j<2;j++)reward[j]=.57*reward[j]+.43*sqrt(.04+250*max(0.,pay[j])/(dur*(j?1-split:split)));
		#ifdef DIAG
		fprintf(stderr,"round=%d local_share=%.3f point_gains=%.7f,%.7f\n",i,split,
			100*(exp(field)-exp(z))/(Q+100000*(n-1)),100*(exp(best.val)-exp(field))/(Q+100000*(n-1)));
		#endif
	}
	stage("refine");
	#ifdef DIAG
	fprintf(stderr,"prefixes=%lld joins=%lld improved=%lld\n",Bank::queries,Bank::joins,Bank::hits);
	#endif
	#ifdef DIAG
	fprintf(stderr,"elites=%d cost_multiplier=%.6g accepted/attempted base=%lld/%lld reverse=%lld/%lld chain=%lld/%lld\n",
		Elite::count,dualRate,path.hits[0],path.trials[0],path.hits[1],path.trials[1],path.hits[2],path.trials[2]);
	#endif
}
int main(){solve();stage("final");output();return 0;}
