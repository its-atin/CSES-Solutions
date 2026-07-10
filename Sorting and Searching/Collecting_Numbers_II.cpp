// ===========================================================
//   ██╗ █████╗ ███╗   ███╗ █████╗  ██████╗ ██╗  ██╗███████╗
//   ██║██╔══██╗████╗ ████║██╔══██╗██╔════╝ ██║  ██║╚════██║
//   ██║███████║██╔████╔██║███████║██║  ███╗███████║    ██╔╝
//   ██║██╔══██║██║╚██╔╝██║██╔══██║██║   ██║╚════██║   ██╔╝
//   ██║██║  ██║██║ ╚═╝ ██║██║  ██║╚██████╔╝     ██║   ██║
//   ╚═╝╚═╝  ╚═╝╚═╝     ╚═╝╚═╝  ╚═╝ ╚═════╝      ╚═╝   ╚═╝
// ===========================================================

#include <bits/stdc++.h>
#include <ext/pb_ds/assoc_container.hpp>
#include <ext/pb_ds/tree_policy.hpp>

using namespace std;
using namespace __gnu_pbds;

// ==============================================================================
// TYPE DEFINITIONS & PBDS
// ==============================================================================

using ll = long long;
using ull = unsigned long long;
using ld = long double;

using pii = pair<int, int>;
using pll = pair<ll, ll>;

using vi = vector<int>;
using vl = vector<ll>;
using vc = vector<char>;
using vs = vector<string>;
using vpii = vector<pii>;
using vpll = vector<pll>;

using vvi = vector<vi>;
using vvl = vector<vl>;
using vvc = vector<vc>;

using mpii = map<int, int>;
using mpll = map<ll, ll>;

// PBDS Utils:
// 1. find_by_order(k): Returns iter to the k-th smallest element (0-indexed)
// 2. order_of_key(x): Returns number of items strictly smaller than x

template <typename T>
using maxheap = priority_queue<T>;

template <typename T>
using minheap = priority_queue<T, vector<T>, greater<T>>;

template <class T>
using ordered_set = tree<T, null_type, less<T>, rb_tree_tag, tree_order_statistics_node_update>;

typedef tree<pair<int, int>, null_type, less<pair<int, int>>, rb_tree_tag, tree_order_statistics_node_update> ordered_multiset;

// ==============================================================================
// MACROS & CONSTANTS
// ==============================================================================

#define pb push_back
#define pf push_front
#define ff first
#define ss second
#define sz(x) (int)(x).size()
#define all(x) (x).begin(), (x).end()
#define rall(x) (x).rbegin(), (x).rend()
#define srt(x) sort(all(x))
#define rsrt(x) sort(rall(x))
#define rev(x) reverse(all(x))
#define lb lower_bound
#define ub upper_bound
#define uni(v) v.resize(unique(all(v)) - v.begin())
#define FOR(i, a, b) for (ll i = ((ll)(a)); i <= ((ll)(b)); i++)
#define ROF(i, a, b) for (ll i = ((ll)(b)); i >= ((ll)(a)); i--)
#define FO(i, a) for (ll i = (0); i < ((ll)(a)); i++)
#define RO(i, a) for (ll i = ((ll)(a)) - 1; i >= (0); i--)
#define print(x) cout << x << '\n'
#define prints(x) cout << x << ' '
#define endl '\n'
#define pq(x) priority_queue<x>
#define pqg(x) priority_queue<x, vector<x>, greater<x>>
#define ve(x) vector<x>

const int MOD = (int)1e9 + 7;
const int MOD2 = 998244353;
const ll INF = (ll)2e18;
const double EPS = 1e-9;
const int MAXM = (int)2e5 + 5;

// --- Vector I/O ---
template <typename T>
istream &operator>>(istream &in, vector<T> &a)
{
    for (auto &x : a)
        in >> x;
    return in;
}
template <typename T>
ostream &operator<<(ostream &out, vector<T> &a)
{
    for (auto &x : a)
        out << x << ' ';
    return out;
}

// ==============================================================================
// DEBUGGING UTILITIES
// ==============================================================================

#ifndef ONLINE_JUDGE

void _print(int a) { cerr << a; }
void _print(string a) { cerr << a; }
void _print(char a) { cerr << a; }

template <class T>
void _print(vector<T> v)
{
    cerr << "[ ";
    for (auto i : v)
    {
        _print(i);
        cerr << " ";
    }
    cerr << "]";
}

template <class T, class V>
void _print(map<T, V> v)
{
    cerr << "[ ";
    for (auto [i, j] : v)
    {
        cerr << "{ ";
        _print(i);
        cerr << " ";
        _print(j);
        cerr << " }";
    }
    cerr << "]";
}

#define debug(x)             \
    do                       \
    {                        \
        cerr << #x << " = "; \
        _print(x);           \
        cerr << '\n';        \
    } while (0);

#else
#define debug(x)
#endif

// ==============================================================================
// MATH & COMBINATORICS & NUMBER THEORY
// ==============================================================================

ll binexp(ll base, ll exp, ll m = MOD) // O(log exp)
{
    ll res = 1;
    base %= m;
    while (exp > 0)
    {
        if (exp % 2 == 1)
            res = (res * base) % m;
        base = (base * base) % m;
        exp /= 2;
    }
    return res;
}

ll modInverse(ll n, ll m = MOD) { return binexp(n, m - 2, m); } // O(log m) = O(1)

ll fact[MAXM], invFact[MAXM];
void precomputeFactorials(int n = MAXM - 1, ll m = MOD) // O(n) pp
{
    fact[0] = 1;
    invFact[0] = 1;
    for (int i = 1; i <= n; i++)
        fact[i] = (fact[i - 1] * i) % m;
    invFact[n] = modInverse(fact[n], m);
    for (int i = n - 1; i >= 1; i--)
        invFact[i] = (invFact[i + 1] * (i + 1)) % m;
}

ll nCr(ll n, ll r, ll m = MOD) // O(1) access after O(n) pp
{
    if (r < 0 || r > n)
        return 0;
    return ((1ll * fact[n] * invFact[r] % m) * invFact[n - r]) % m;
}

vector<int> primes;
bool is_prime[MAXM]; // O(n)
int spf[MAXM];       // O(n)

void sieve(int n = MAXM - 1) // O(n log log n)
{
    fill(is_prime, is_prime + n + 1, true);
    is_prime[0] = is_prime[1] = false;
    for (int i = 0; i <= n; i++)
        spf[i] = i;

    spf[0] = spf[1] = -1; // INVALID

    for (int p = 2; p * p <= n; p++)
    {
        if (is_prime[p])
        {
            for (int i = p * p; i <= n; i += p)
            {
                is_prime[i] = false;
                if (spf[i] == i)
                    spf[i] = p;
            }
        }
    }
    for (int p = 2; p <= n; p++)
        if (is_prime[p])
            primes.pb(p);
}

bool isprime(int x) { return is_prime[x]; }

// ==============================================================================
// DATA STRUCTURES: FWT, DSU, STR_HASH, BIT
// ==============================================================================

// ==============================================================================
// I/O & MAIN STRUCTURE
// ==============================================================================

void setIO(string n = "")
{
    ios_base::sync_with_stdio(0);
    cin.tie(0);
    cout.tie(0);
    if (sz(n))
    {
        if (!freopen((n + ".in").c_str(), "r", stdin) || !freopen((n + ".out").c_str(), "w", stdout))
        {
            cerr << "Failed to open files" << endl;
            exit(1);
        }
    }
}

void solve()
{
    ll n, m;
    cin >> n >> m;

    vpll a(n), b(m), inv;
    FO(i, n)
    {
        cin >> a[i].ff;
        a[i].ss = i + 1;
        inv.emplace_back(a[i].ss, a[i].ff);
    }

    FO(i, m)
    {
        cin >> b[i].ff >> b[i].ss;
    }

    srt(a);

    ll ans = 1;

    FOR(i, 1, n - 1)
    {
        if (a[i].ss < a[i - 1].ss)
        {
            ans++;
        }
    }

    FO(i, m)
    {
        ll p = b[i].ff, q = b[i].ss;
        if (p > q)
        {
            swap(p, q);
        }

        if (abs(inv[p - 1].ss - inv[q - 1].ss) == 1)
        {
            if (inv[p - 1].ss < inv[q - 1].ss)
            {
                ans++;
                if (inv[p - 1].ss != 1 && a[inv[p - 1].ss - 2].ss < q && a[inv[p - 1].ss - 2].ss > p)
                {
                    ans--;
                }
                if (inv[q - 1].ss != n && a[inv[q - 1].ss].ss < q && a[inv[q - 1].ss].ss > p)
                {
                    ans--;
                }
            }
            else
            {
                ans--;
                if (inv[p - 1].ss != n && a[inv[p - 1].ss].ss < q && a[inv[p - 1].ss].ss > p)
                {
                    ans++;
                }
                if (inv[q - 1].ss != 1 && a[inv[q - 1].ss - 2].ss < q && a[inv[q - 1].ss - 2].ss > p)
                {
                    ans++;
                }
            }
        }
        else
        {

            if (inv[p - 1].ss != 1 && a[inv[p - 1].ss - 2].ss < q && a[inv[p - 1].ss - 2].ss > p)
            {
                ans--;
            }
            if (inv[p - 1].ss != n && a[inv[p - 1].ss].ss < q && a[inv[p - 1].ss].ss > p)
            {
                ans++;
            }
            if (inv[q - 1].ss != 1 && a[inv[q - 1].ss - 2].ss < q && a[inv[q - 1].ss - 2].ss > p)
            {
                ans++;
            }
            if (inv[q - 1].ss != n && a[inv[q - 1].ss].ss < q && a[inv[q - 1].ss].ss > p)
            {
                ans--;
            }
        }
        print(ans);
        swap(a[inv[p - 1].ss - 1].ss, a[inv[q - 1].ss - 1].ss);
        swap(inv[p - 1].ss, inv[q - 1].ss);
    }
}

int main()
{
    setIO(""); // Pass file name here if working on USACO or file-based problems

    // Uncomment precomputations if required by the problem
    // precomputeFactorials();
    // sieve();

    int t = 1;
    // cin >> t;

    while (t--)
    {
        solve();
    }
    return 0;
}