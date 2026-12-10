#pragma once

// Once all unknown exterior rows are pairwise nonadjacent, every mixed
// triangle still to be added contains exactly one of them. Enumerate their
// distinct labels by size and sum rather than enumerating mask tuples.
class IndependentSums {
    std::array<std::array<std::vector<Mask>,110>,8> sets;
    int maximum;
public:
    explicit IndependentSums(int m):maximum(m) {
        for(Mask s=1;s<bit(m-1);++s) {
            int k=std::popcount(s);
            if(k>7) continue;
            int sum=0;
            for(Mask t=s;t;t&=t-1) sum+=1+first(t);
            sets[k][sum].push_back(s);
        }
    }
    bool filter(const Graph& g,const Graph& w,const std::array<int,256>& edges,
                Mask todo,const std::array<Mask,7>& fixed,Domains& dom) const {
        for(Mask t=todo;t;t&=t-1) if(w.row[first(t)]&todo) return true;
        int base=std::accumulate(g.triangles.begin(),g.triangles.begin()+16,0)/3;
        int k=std::popcount(todo);
        std::array<std::array<int,256>,7> value;
        std::array<Mask,7> labels{};
        Mask all_labels=0;
        for(Mask t=todo;t;t&=t-1) {
            int x=first(t);
            base-=w.triangles[x];
            for(Mask a:dom[x]) {
                int n=w.triangles[x]+edges[a];
                for(Mask e=w.row[x];e;e&=e-1) n+=std::popcount(a&fixed[first(e)]);
                value[x][a]=n;
                if(n>=1 && n<maximum) labels[x]|=bit(n-1);
            }
            if(!labels[x]) return false;
            all_labels|=labels[x];
        }
        if(std::popcount(all_labels)<k) return false;
        int total=maximum*(maximum+1)/2;
        Mask supported=0;
        for(int omitted=3;omitted<=(maximum==17 ? 15 : 33) && supported!=all_labels;omitted+=3) {
            int sum=(total-omitted)/3-base;
            if(sum<0 || sum>=110) continue;
            for(Mask s:sets[k][sum]) {
                if(s&~all_labels || !(s&~supported)) continue;
                Mask available=full(maximum-1)^s;
                bool omissions=false;
                if(maximum==17) omissions=available&bit(omitted-1);
                else for(int a=1;a*2<omitted && a<maximum;++a) {
                    int b=omitted-a;
                    if(b<maximum && (available&bit(a-1)) && (available&bit(b-1))) {omissions=true;break;}
                }
                if(!omissions) continue;
                bool meets=true;
                for(Mask t=todo;t;t&=t-1) if(!(labels[first(t)]&s)) {meets=false;break;}
                if(meets) supported|=s;
            }
        }
        for(Mask t=todo;t;t&=t-1) {
            int x=first(t);
            auto& options=dom[x];
            options.erase(std::remove_if(options.begin(),options.end(),[&](Mask a) {
                int n=value[x][a];
                return n<1 || n>=maximum || !(supported&bit(n-1));
            }),options.end());
            if(options.empty()) return false;
        }
        return true;
    }
};
