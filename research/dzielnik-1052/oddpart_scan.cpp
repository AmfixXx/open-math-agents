// Reproduce conditional witness scan (g++ -O3 -std=c++17).
// No claim of primality or historical novelty.
#include <cstdio>
#include <cstdint>
#include <initializer_list>
#include <vector>
#include <map>
using U=uint64_t; using W=__uint128_t;
U powm(U x,U t,U d){U y=1;while(t){if(t&1)y=(W)y*x%d;x=(W)x*x%d;t>>=1;}return y;}
int main(){const int J=20000000;std::vector<int> spf(J+1);for(int i=2;i<=J;i++)if(!spf[i]){spf[i]=i;if((U)i*i<=J)for(int j=i*i;j<=J;j+=i)if(!spf[j])spf[j]=i;}
for(int k:{12,13}){U step=1ULL<<(k+1);std::map<U,U> best;U checked=0;for(U j=1;j<=J;j++){U d=j*step+1;if(d%3!=2||d%5==0||d%7==0||d%11==0||d%13==0||d%17==0||d%19==0||d%23==0||d%31==0)continue;checked++;U t=j;while(t%2==0)t/=2;U x=11;for(int z=0;z<k;z++)x=(W)x*x%d;if(powm(x,t,d)!=d-1)continue;U a=t;while(a>1){U p=spf[a];while(t%p==0&&powm(x,t/p,d)==d-1)t/=p;while(a%p==0)a/=p;}if(!best.count(t)){best[t]=d;}}
for(auto [t,d]:best)printf("%d %llu %llu\n",k,(unsigned long long)t,(unsigned long long)d);fprintf(stderr,"complete %d checked %llu, distinct %zu\n",k,(unsigned long long)checked,best.size());}}
