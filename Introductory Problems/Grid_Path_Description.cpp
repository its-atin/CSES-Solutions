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
#define FOR(i, a, b) for (int i = ((ll)(a)); i <= ((ll)(b)); i++)
#define ROF(i, a, b) for (int i = ((ll)(b)); i >= ((ll)(a)); i--)
#define FO(i, a) for (int i = (0); i < ((ll)(a)); i++)
#define RO(i, a) for (int i = ((ll)(a)) - 1; i >= (0); i--)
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

bool in(int x, int y) { return 0 <= x && x < 7 && 0 <= y && y < 7; }

bool can(int x, int y, bool vis[][7]) { return in(x, y) && !vis[x][y]; }

pii moves(char c)
{
    if (c == 'R')
        return {0, 1};
    if (c == 'L')
        return {0, -1};
    if (c == 'U')
        return {-1, 0};
    return {1, 0};
}

int solver(const string &s, bool vis[][7], int idx, int x, int y, int &cnt)
{
    if (idx == 48)
    {
        if (x == 6 && y == 0)
            return 1;
        return 0;
    }
    if (x == 6 && y == 0)
    {
        return 0;
    }
    if ((can(x + 1, y, vis) == can(x - 1, y, vis)) && (can(x, y + 1, vis) == can(x, y - 1, vis)) && (can(x + 1, y, vis) != can(x, y + 1, vis)))
    {
        return 0;
    }
    if ((can(x + 1, y + 1, vis) && !can(x, y + 1, vis) && !can(x + 1, y, vis)) ||
        (can(x - 1, y + 1, vis) && !can(x, y + 1, vis) && !can(x - 1, y, vis)) ||
        (can(x + 1, y - 1, vis) && !can(x, y - 1, vis) && !can(x + 1, y, vis)) ||
        (can(x - 1, y - 1, vis) && !can(x, y - 1, vis) && !can(x - 1, y, vis)))
    {
        return 0;
    }
    if (s[idx] != '?')
    {
        pii p = moves(s[idx]);
        x += p.first;
        y += p.second;
        if (!in(x, y) || vis[x][y])
            return 0;
        vis[x][y] = 1;
        int ways = solver(s, vis, idx + 1, x, y, cnt);
        vis[x][y] = 0;
        return ways;
    }
    else
    {
        int ways = 0;
        for (char c : {'U', 'D', 'L', 'R'})
        {
            int i = x + moves(c).first, j = y + moves(c).second;
            if (in(i, j) && !vis[i][j])
            {
                vis[i][j] = 1;
                ways += solver(s, vis, idx + 1, i, j, cnt);
                vis[i][j] = 0;
            }
        }

        return ways;
    }
}

void solve()
{
    string s;
    cin >> s;

    bool vis[7][7];
    memset(vis, 0, sizeof(vis));

    vis[0][0] = 1;

    int cnt = 0, c = 0;
    c = solver(s, vis, 0, 0, 0, cnt);

    print(c);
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