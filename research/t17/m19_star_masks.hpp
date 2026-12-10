#pragma once

// For an unassigned exterior vertex x consider all 256 possible new stars
// from x to the cone neighbours. Classify the retained seven-sets once.
class StarMasks {
    using Word=std::uint64_t;
    using Column=std::array<Word,4>;
    std::array<Column,256> supersets{};
public:
    using Forbidden=std::array<Column,7>;
    StarMasks() {
        for(Mask a=0;a<256;++a) for(Mask b=0;b<256;++b)
            if((b&a)==a) supersets[a][b/64]|=Word{1}<<(b%64);
    }
    static bool contains(const Column& blocked,Mask a) {return (blocked[a/64]>>(a%64))&1;}
    void add(Column& blocked,Mask required) const {
        if(contains(blocked,required)) return;
        for(int k=0;k<4;++k) blocked[k]|=supersets[required][k];
    }
    void classify(const Graph& g,Mask todo,const fast_witness::Table& table,Forbidden& blocked) const {
        const auto tests=table.vertex_tests(g);
        for(int block=0;block<table.block_count();++block) {
            Word all=tests[8](block),one=0;
            std::array<Word,7> external{};
            for(int x=0;x<7 && (all|one);++x) {
                Word pass=external[x]=tests[9+x](block);
                one=(one&pass)|((todo&bit(x)) ? (all&~pass) : 0);
                all&=pass;
            }
            std::array<Word,8> internal{};
            for(int i=0;i<8 && (all|one);++i) {
                const auto& row=tests[i];
                internal[i]=row(block);
                one&=internal[i];
                all&=row.kept[block]|row.low_one[block]|row.high_one[block];
            }
            for(Word a=all;a;a&=a-1) {
                int offset=std::countr_zero(a);
                Word column=Word{1}<<offset;
                Mask keep=65535^table.deletion_at(64*block+offset),required=0;
                for(int i=0;i<8;++i) if(!(internal[i]&column)) required|=bit(i);
                for(Mask t=(keep>>9)&todo;t;t&=t-1) add(blocked[first(t)],required);
            }
            for(Word a=one;a;a&=a-1) {
                int offset=std::countr_zero(a);
                Word column=Word{1}<<offset;
                Mask keep=65535^table.deletion_at(64*block+offset);
                for(Mask t=todo;t;t&=t-1) {
                    int x=first(t);
                    if(external[x]&column) continue;
                    bool need_one=(keep&g.row[9+x])!=0;
                    for(Mask s=keep&255;s;s&=s-1) {
                        Mask low=s&(-s);
                        if(need_one) add(blocked[x],low);
                        else for(Mask u=s&(s-1);u;u&=u-1) add(blocked[x],low|(u&(-u)));
                    }
                    break;
                }
            }
        }
    }
};
