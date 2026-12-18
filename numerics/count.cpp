// Segmented exact enumeration for Jones--Zvonkin, Table 5.
// C++17. One thread, O(sqrt(limit) + block_size) memory.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
#include <cstdlib>
using u64 = std::uint64_t;
using u32 = std::uint32_t;

static bool prime(u64 p) {
    if (p < 2) return false;
    for (u64 i = 2; i*i <= p; ++i) if (p%i == 0) return false;
    return true;
}
static bool bcc(u64 p) {
    if (!prime(p)) return false;
    u64 n = p + 2;
    for (u64 r = 2; r*r <= n; ++r) {
        if (n%r == 0 && r%4 != 3) return false;
        while (n%r == 0) n /= r;
    }
    return n == 1 || n%4 == 3;
}
static u64 odd_multiple(u64 a, u64 q) {
    u64 h = (a + q - 1)/q;
    return (h | 1ULL)*q;
}
int main(int argc, char** argv) {
    const int k = argc > 1 ? std::atoi(argv[1]) : 10;
    if (k < 1 || k > 11) return 2;
    u64 limit = 1;
    for(int i=0;i<k;++i) limit *= 10;
    const u32 root = u32(std::sqrt(double(limit + 2)))+1;
    std::vector<bool> composite(root+1);
    std::vector<u32> primes;
    for (u64 r = 3; r <= root; r += 2) if (!composite[r]) {
        primes.push_back(u32(r));
        for (u64 j = r*r; j <= root; j += 2*r) composite[j] = true;
    }
    constexpr u64 block = 65536;
    std::vector<unsigned char> bad(block), repeated(block);
    std::vector<u64> rest(block);
    u64 cnt = 0, sq = 0, pi = 1, cut = 10;
    // 2 is prime but fails, since 2+2 is divisible by 2.
    assert(!bcc(2) && bcc(5) && bcc(7));
    std::cout << "x,pi,bcc,squarefree_shift\n";
    for (u64 lo = 3; lo <= limit; lo += 2*block) {
        const u64 len = std::min(block,(limit-lo)/2+1), hi = lo + 2*len-2;
        std::fill_n(bad.begin(),len,0);
        std::fill_n(repeated.begin(),len,0);
        for (u64 i = 0; i < len; ++i) rest[i] = lo+2*i+2;
        for (u64 q: primes) {
            if (q*q > hi+2) break;
            u64 first = std::max(q*q,odd_multiple(lo,q));
            for (u64 i=(first-lo)/2; i<len; i+=q) bad[i]=1;
            u64 start = (odd_multiple(lo+2,q)-lo-2)/2;
            if (q%4 == 1) {
                for (u64 i=start; i<len; i+=q) rest[i]=0;
            } else {
                // Each step removes q once, including if q divides p+2 repeatedly.
                for (u64 i=start; i<len; i+=q) rest[i]/=q;
                for (u64 power=q*q; power<=hi+2;) {
                    for (u64 i=(odd_multiple(lo+2,power)-lo-2)/2; i<len; i+=power) {
                        rest[i]/=q;
                        repeated[i]=1;
                    }
                    if (power > (hi+2)/q) break;
                    power*=q;
                }
            }
        }
        for (u64 i=0; i<len; ++i) {
            u64 p=lo+2*i;
            // The remaining nonzero factor is 1 or a single prime > sqrt(hi+2).
            bool ok = !bad[i] && (rest[i]==1 || rest[i]%4==3);
            if (p<=100000) { assert(prime(p)==!bad[i]); assert(bcc(p)==ok); }
            pi += !bad[i];
            cnt += ok;
            sq += ok && !repeated[i];
            if (p+1 == cut) {
                std::cout<<cut<<","<<pi<<","<<cnt<<","<<sq<<std::endl;
                cut*=10;
            }
        }
    }
}
