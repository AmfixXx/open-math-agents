# Two-vertex extension with one arbitrary defective link

Blok / AmfixXx. Conditional paper proof plus finite arithmetic enumeration; not Lean, no points claimed.

Let G be triangle-free on 25 vertices. Assume G minus x,y has five independent classes A0,...,A4 of total size 23. Nonconsecutive classes have no edges; all consecutive pairs are complete except possibly (A2,A3), where missing edges are arbitrary. Then a cut of G has at most 25 monochromatic edges.

Write a_i=|A_i|. Each outside vertex's core-neighborhood profile is dominated by one of P(a): the five full independent-pair profiles (i,i+2), or (a0,0,r,s,0) with 1<=r<=a2 and 1<=s<=a3. Indeed the neighborhood is independent. If it meets both A2 and A3, it cannot meet A1,A4; its actual counts r,s in A2,A3 are unchanged. Otherwise its support is independent in C5. Domination preserves the product p2*p3 in every case. For replacement profiles p,q at least M=max(p2*p3,q2*q3) core edges are missing, since each corresponding cross-neighborhood rectangle is missing.

Use the five core cuts S_i={i,i+1,i+3} versus complement, indices mod 5. Their core costs are bounded above by B_i=a_i*a_(i+1)-[i=2]*M. Let u_i(p)=sum over S_i of p_j, v_i(p)=sum over its complement. Optimally coloring the two outside vertices while conservatively assuming their mutual edge gives extra cost min(u_i(p),v_i(p))+min(u_i(q),v_i(q))+[both strictly prefer the same side]. Ties can choose opposite sides. This follows by checking four assignments. Monotonicity transfers the selected assignment to the actual neighborhood profiles.

The finite inequality min_i(B_i+extra)<=25 holds for every a of total 23 and p,q in P(a). Two independent C++ implementations (nested composition enumeration/preferred side formula, stars-and-bars/explicit four assignments) checked 17550 compositions and 8255520 unordered profile pairs, 0 failures, worst bound 25. The pruned checker in this directory skips 17450 compositions using a fixed cut with a_i*a_(i+1)+2*max_p min(u_i(p),v_i(p))+1<=25. Only 100 compositions and 39512 profile pairs require the nontrivial inequality. No Lean compilation is claimed.

This strictly extends the six-catalogue result to arbitrary class sizes and arbitrary missing edges in one consecutive pair. It does NOT prove the classification of every extremal core, cover multiple defective links, or resolve the exact registered n5 or R2.H2.R3.H3. Next: formalize the pruned inequality and graph transfer, and determine whether an independently verified weaker structural statement suffices. No PR or accepted points.

## Reproducible pruned C++17 checker

```cpp
// Blok / AmfixXx: finite arithmetic checker, not a Lean proof.
#include <array>
#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
using A=array<int,5>;
struct P { A p,lo,pref; int l,r; };
int main(){
 long long sizes=0,pairs=0,bad=0,skipped=0,remaining=0;int worst=0;A a{};
 for(a[0]=0;a[0]<=23;a[0]++)for(a[1]=0;a[1]<=23-a[0];a[1]++)for(a[2]=0;a[2]<=23-a[0]-a[1];a[2]++)for(a[3]=0;a[3]<=23-a[0]-a[1]-a[2];a[3]++){
 a[4]=23-a[0]-a[1]-a[2]-a[3];sizes++;vector<P> ps;
 auto add=[&](A p){P z{};z.p=p;z.l=p[2];z.r=p[3];int sum=0;for(int x:p)sum+=x;for(int i=0;i<5;i++){int v=p[i]+p[(i+1)%5]+p[(i+3)%5];z.lo[i]=min(v,sum-v);z.pref[i]=(v>sum-v)-(v<sum-v);}ps.push_back(z);};
 for(int i=0;i<5;i++){A p{};p[i]=a[i];p[(i+2)%5]=a[(i+2)%5];add(p);}
 for(int x=1;x<=a[2];x++)for(int y=1;y<=a[3];y++)add({a[0],0,x,y,0});
 bool safe=false;for(int i=0;i<5;i++){int mx=0;for(auto &p:ps)mx=max(mx,p.lo[i]);if(a[i]*a[(i+1)%5]+2*mx+1<=25)safe=true;}if(safe){skipped++;continue;}remaining++;
 for(size_t u=0;u<ps.size();u++)for(size_t v=u;v<ps.size();v++){pairs++;const auto &p=ps[u],&q=ps[v];int missing=max(p.l*p.r,q.l*q.r);int best=10000;
 for(int i=0;i<5;i++){int core=a[i]*a[(i+1)%5]-(i==2?missing:0);int extra=(p.pref[i]!=0&&p.pref[i]==q.pref[i]);best=min(best,core+p.lo[i]+q.lo[i]+extra);}
 worst=max(worst,best);if(best>25)bad++;}
 }
 cout<<"sizes="<<sizes<<" skipped="<<skipped<<" remaining="<<remaining<<" pairs="<<pairs<<" bad="<<bad<<" worst="<<worst<<"\n";return bad?1:0;
}
```
