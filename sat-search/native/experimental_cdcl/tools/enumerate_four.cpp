// Exhaust all normalized four-input signal sets reachable in <=6 gates.
// Output is a sound lower-bound table; 7 means not reachable in <=6 gates.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using Key=std::array<std::uint16_t,5>;
struct Hash { std::size_t operator()(const Key& k) const {
  std::uint64_t v=0; for(auto a:k) v=(v*0x9e3779b97f4a7c15ULL)^a;
  v^=v>>30;v*=0xbf58476d1ce4e5b9ULL;v^=v>>27;v*=0x94d049bb133111ebULL;return v^(v>>31);
}};
std::array<std::unordered_set<Key,Hash>,6> seen;
std::array<std::uint8_t,32768> lower;
std::array<int,10> sig{{0xAAAA,0xCCCC,0xF0F0,0xFF00}};
void visit(int depth) {
  Key key{};
  for(int i=0;i<depth;++i) key[i]=sig[4+i];
  std::sort(key.begin(),key.end());
  if(!seen[depth].insert(key).second) return;
  int count=4+depth;
  std::array<int,144> candidates{};int size=0;
  for(int i=0;i<count;++i) for(int j=i+1;j<count;++j) {
    int a=sig[i],b=sig[j];
    for(int f:{a&b,a&(~b&65535),(~a&65535)&b,a|b}) {
      lower[f>>1]=std::min(lower[f>>1],static_cast<std::uint8_t>(depth+1));
      if(depth<5&&f&&std::find(sig.begin(),sig.begin()+count,f)==sig.begin()+count)
        candidates[size++]=f;
    }
  }
  if(depth==5)return;
  std::sort(candidates.begin(),candidates.begin()+size);
  auto end=std::unique(candidates.begin(),candidates.begin()+size);
  for(auto it=candidates.begin();it!=end;++it){sig[count]=*it;visit(depth+1);}
}
int main(){lower.fill(7);lower[0]=0;for(int i=0;i<4;++i)lower[sig[i]>>1]=0;visit(0);
  std::array<int,8> counts{};for(auto x:lower)++counts[x];
  for(auto c:counts)std::cerr<<c<<' ';std::cerr<<'\n';
  for(std::size_t i=0;i<lower.size();++i) std::cout<<int(lower[i])<<(i+1==lower.size()?'\n':',');
}
