// Exhaustive normalized signal-set enumeration, retaining one shortest witness
// per reachable function. Compile -O3 -std=c++17. Output a C++ header.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
struct Gate { int op,a,b; };
using Key=std::array<std::uint16_t,5>;
struct Hash { std::size_t operator()(const Key& k) const {
  std::uint64_t v=0; for(auto a:k) v=(v*0x9e3779b97f4a7c15ULL)^a;
  v^=v>>30;v*=0xbf58476d1ce4e5b9ULL;v^=v>>27;v*=0x94d049bb133111ebULL;return v^(v>>31);
}};
struct Enumerator {
  int n,mask; std::array<int,10> sig{}; std::array<Gate,6> gates{};
  std::array<std::unordered_set<Key,Hash>,6> seen;
  std::vector<int> sizes;
  std::vector<std::uint64_t> codes;
  explicit Enumerator(int n):n(n),mask((1<<(1<<n))-1),sizes((mask+1)/2,7),codes((mask+1)/2,0) {
    sizes[0]=0;
    for(int i=0;i<n;++i){for(int r=0;r<(1<<n);++r) if(r&(1<<i))sig[i]|=1<<r;sizes[sig[i]>>1]=0;}
  }
  void visit(int depth) {
    Key key{};for(int i=0;i<depth;++i)key[i]=sig[n+i];std::sort(key.begin(),key.end());
    if(!seen[depth].insert(key).second)return;
    const int count=n+depth;
    std::array<std::pair<int,Gate>,144> next{};int m=0;
    for(int i=0;i<count;++i)for(int j=i+1;j<count;++j){
      int a=sig[i],b=sig[j]; int fs[]={a&~b,~a&b,a&b,a|b};
      for(int o=0;o<4;++o){int f=fs[o];if(!f||std::find(sig.begin(),sig.begin()+count,f)!=sig.begin()+count)continue;
        Gate g{o,i,j};
        if(sizes[f>>1]>depth+1){
          gates[depth]=g;std::uint64_t code=depth+1;
          for(int k=0;k<=depth;++k){auto h=gates[k];
            unsigned byte=(h.b*(h.b-1)/2+h.a)*4+h.op;
            code|=std::uint64_t(byte)<<(3+8*k);
          }
          sizes[f>>1]=depth+1;codes[f>>1]=code;
        }
        if(depth<5)next[m++]={f,g};
      }
    }
    if(depth==5)return;
    std::sort(next.begin(),next.begin()+m,[](const auto&a,const auto&b){return a.first<b.first;});
    for(int i=0;i<m;++i){if(i&&next[i].first==next[i-1].first)continue;sig[count]=next[i].first;gates[depth]=next[i].second;visit(depth+1);}
  }
  void print(){visit(0);std::cerr<<n<<" inputs: "<<std::count_if(sizes.begin(),sizes.end(),[](int s){return s<=6;})<<" normalized functions\n";
    std::cout<<"inline constexpr std::array<std::uint64_t,"<<codes.size()<<"> witness"<<n<<"{{\n";
    for(std::size_t i=0;i<codes.size();++i){std::cout<<codes[i]<<"ULL,";if(i%12==11)std::cout<<'\n';}std::cout<<"\n}};\n";
  }
};
int main(){std::cout<<"#pragma once\n#include <array>\n#include <cstdint>\nnamespace synsat { namespace detail {\n";for(int n=2;n<=4;++n){Enumerator e(n);e.print();}std::cout<<"}}\n";}
