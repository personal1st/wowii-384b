#pragma once
#include <bitset>

// H ranges over the triples whose retention in the cone permits deletion of
// the other six cone vertices. Three exterior deletions suffice for a witness.
using MatchingBlock=std::array<unsigned,4>; // distinguished isolate, then sorted caps
static void matching_restrictions(const Graph& cone,const Graph& w,
                                  const std::array<int,256>& cost,Domains& domains,
                                  std::vector<MatchingBlock>* blocks=nullptr) {
    int edges=0;
    for(int u=0;u<7;++u) {
        if(two(w.row[u])) return;
        edges+=count(w.row[u]);
    }
    edges/=2;
    if(edges<2) return;
    using Triples=std::bitset<84>; // C(9,3)
    std::vector<unsigned> retained;
    for(unsigned h=7;h<512;h=next_set(h))
        if(removable(cone,full(9)^h)) retained.push_back(h);
    std::array<Triples,8> contains;
    std::array<Triples,256> two_contacts;
    for(unsigned h=0;h<retained.size();++h) {
        for(int i=0;i<8;++i) if(retained[h]&bit(i)) contains[i].set(h);
        for(int a=0;a<256;++a) if(two(a&retained[h])) two_contacts[a].set(h);
    }
    std::vector<Triples> edge_hits;
    for(int i=0;i<8;++i) for(int j=0;j<i;++j) if(cone.row[i]&bit(j))
        edge_hits.push_back(contains[i]|contains[j]);

    // If two other components already yield a deletion apiece on H, the
    // endpoints of this matching edge cannot have even one neighbour on H.
    auto cap=[&](const Triples& blocked) {
        unsigned mask=255;
        for(int i=0;i<8;++i) if((blocked&contains[i]).any()) mask^=bit(i);
        return mask;
    };
    std::array<unsigned,256> labels{};
    const int maximum=cone.triangles[8];
    for(unsigned a=0;a<256;++a) for(unsigned b=0;b<a;++b) {
        int k=count(a&b),p=k+cost[a],q=k+cost[b];
        if(k>0 && p!=q && p<maximum && q<maximum)
            labels[a|b]|=bit(p)|bit(q);
    }
    for(int i=0;i<8;++i) for(unsigned a=0;a<256;++a)
        if(a&bit(i)) labels[a]|=labels[a^bit(i)];
    std::vector<unsigned> isolated;
    for(unsigned a=0;a<256;++a) if(cost[a]>0 && cost[a]<maximum) {
        bool supported=true;
        for(unsigned m=a;m;m&=m-1)
            if(!(cone.row[first(m)]&a)) supported=false;
        if(supported) isolated.push_back(a);
    }
    // The distinguished isolated vertex has its exact label. The remaining
    // six vertices have three pairs of label domains, each requiring two slots.
    auto six_labels=[&](unsigned x,unsigned y,unsigned z,int fixed_label) {
        unsigned avail=~bit(fixed_label);
        x&=avail; y&=avail; z&=avail;
        return two(x) && two(y) && two(z) && count(x|y)>=4 &&
               count(x|z)>=4 && count(y|z)>=4 && count(x|y|z)>=6;
    };
    Domain pair_caps{},single_masks{};
    for(unsigned i=0;i<edge_hits.size();++i) for(unsigned j=0;j<=i;++j) {
        auto a=edge_hits[i],b=edge_hits[j],ab=a&b;
        if(edges==3) {
            for(unsigned k=0;k<=j;++k) {
                auto c=edge_hits[k],ac=a&c,bc=b&c;
                if((ab&c).any()) continue;
                for(unsigned z:isolated) {
                    auto t=two_contacts[z];
                    if(((ab|ac|bc)&t).any()) continue;
                    unsigned x=cap(bc|((b|c)&t)),y=cap(ac|((a|c)&t)),s=cap(ab|((a|b)&t));
                    if(!six_labels(labels[x],labels[y],labels[s],cost[z])) continue;
                    pair_caps[x]=pair_caps[y]=pair_caps[s]=single_masks[z]=true;
                    if(blocks) {
                        MatchingBlock block{z,x,y,s};
                        std::sort(block.begin()+1,block.end());
                        blocks->push_back(block);
                    }
                }
            }
        } else {
            // Of the three isolates, distinguish the one with largest label.
            for(unsigned z:isolated) if(cost[z]>=3) {
                auto t=two_contacts[z];
                if((ab&t).any()) continue;
                unsigned x=cap(b&t),y=cap(a&t),smaller_labels=0;
                auto blocked=ab|((a|b)&t);
                for(unsigned s:isolated)
                    if(cost[s]<cost[z] && (two_contacts[s]&blocked).none()) smaller_labels|=bit(cost[s]);
                if(!six_labels(labels[x],labels[y],smaller_labels,cost[z])) continue;
                pair_caps[x]=pair_caps[y]=single_masks[z]=true;
                if(blocks) blocks->push_back({z,std::min(x,y),std::max(x,y),0});
                for(unsigned s:isolated)
                    if(cost[s]<cost[z] && (two_contacts[s]&blocked).none()) single_masks[s]=true;
            }
        }
    }
    for(int i=0;i<8;++i) for(unsigned a=0;a<256;++a)
        if(!(a&bit(i))) pair_caps[a]|=pair_caps[a|bit(i)];
    for(int u=0;u<7;++u) {
        const Domain& allowed=w.row[u]?pair_caps:single_masks;
        for(int a=0;a<256;++a) domains[u][a]=domains[u][a] && allowed[a];
    }
    if(blocks) {
        std::sort(blocks->begin(),blocks->end());
        blocks->erase(std::unique(blocks->begin(),blocks->end()),blocks->end());
        std::sort(blocks->begin(),blocks->end(),[](const auto& a,const auto& b) {
            if(a[0]!=b[0]) return a[0]<b[0];
            return count(a[1])+count(a[2])+count(a[3])>count(b[1])+count(b[2])+count(b[3]);
        });
        std::vector<MatchingBlock> maximal;
        for(const auto& b:*blocks) {
            bool covered=false;
            for(auto it=maximal.rbegin();it!=maximal.rend() && (*it)[0]==b[0];++it) {
                std::array<unsigned,3> caps{(*it)[1],(*it)[2],(*it)[3]};
                std::sort(caps.begin(),caps.end());
                do {
                    if(!(b[1]&~caps[0]) && !(b[2]&~caps[1]) && !(b[3]&~caps[2])) {
                        covered=true;break;
                    }
                } while(std::next_permutation(caps.begin(),caps.end()));
                if(covered) break;
            }
            if(!covered) maximal.push_back(b);
        }
        blocks->swap(maximal);
    }
}
