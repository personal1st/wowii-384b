#pragma once

// Sixteen positive distinct labels with maximum 17 or 18 omit just one or
// two integers. Complete the list with dummy vertices for those missing ranks.
using RankMatrix=std::array<std::array<int,18>,18>;

static int assignment_cost(const RankMatrix& a,int n) {
    std::array<int,18> u{},v{},p{},way{};
    for(int i=1;i<=n;++i) {
        p[0]=i;
        int j=0;
        std::array<bool,18> used{};
        std::array<int,18> low;
        low.fill(2*inf);
        do {
            used[j]=true;
            int row=p[j],step=2*inf,next=0;
            for(int k=1;k<=n;++k) if(!used[k]) {
                int reduced=a[row][k]-u[row]-v[k];
                if(reduced<low[k]) {low[k]=reduced;way[k]=j;}
                if(low[k]<step) {step=low[k];next=k;}
            }
            for(int k=0;k<=n;++k) {
                if(used[k]) {u[p[k]]+=step;v[k]-=step;}
                else low[k]-=step;
            }
            j=next;
        } while(p[j]);
        do {
            int previous=way[j]; p[j]=p[previous]; j=previous;
        } while(j);
    }
    return -v[0];
}

static bool rank_budget(const Graph& cone,const Graph& w,
                        const std::array<std::vector<int>,7>& domains,
                        const Labels& cheapest,const Labels& highest,int outside_tris) {
    const int maximum=cone.triangles[8], n=maximum-1;
    std::array<unsigned,7> must,may{};
    must.fill(255);
    for(int u=0;u<7;++u) for(int a:domains[u]) {must[u]&=a;may[u]|=a;}
    auto cone_bound=[&](int i,const std::array<unsigned,7>& masks) {
        int t=cone.triangles[i];
        for(int u=0;u<7;++u) if(masks[u]&bit(i)) {
            t+=count(masks[u]&cone.row[i]);
            for(unsigned m=w.row[u]&full(u);m;m&=m-1)
                t+=bool(masks[first(m)]&bit(i));
        }
        return t;
    };
    RankMatrix small,big;
    for(auto& row:small) row.fill(inf);
    for(auto& row:big) row.fill(inf);
    int base_sum=0;
    for(int i=0;i<8;++i) {
        base_sum+=cone.triangles[i];
        int lo=std::max(1,cone_bound(i,must)),hi=std::min(n,cone_bound(i,may));
        if(lo>hi) return false;
        for(int t=lo;t<=hi;++t) small[i+1][t]=big[i+1][t]=0;
    }
    for(int u=0;u<7;++u) for(int t=1;t<=n;++t) if(cheapest[u][t]<inf) {
        small[9+u][t]=2*t+cheapest[u][t];
        big[9+u][t]=-2*t-highest[u][t];
    }
    int target=2*(maximum*n/2-base_sum)+3*outside_tris;
    for(int flavour=0;flavour<(maximum==18?2:1);++flavour) {
        for(int i=16;i<=n;++i) for(int t=1;t<=n;++t) {
            int residue=flavour?(i==16?1:2):0;
            bool usable=t%3==residue;
            small[i][t]=usable?2*t:inf;
            big[i][t]=usable?-2*t:inf;
        }
        if(assignment_cost(small,n)<=target && -assignment_cost(big,n)>=target) return true;
    }
    return false;
}
