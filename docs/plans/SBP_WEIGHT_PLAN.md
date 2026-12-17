# A private encoding of approximate counting

The input has $\ell^2$ bits, with $\ell=2^m$ and $m\ge1$. The promise
accepts weight at least $\ell$ and rejects weight at most $\ell/2$.
The encoding hides a binary description of the weight in additive
shares. It certifies the resulting sums by routing flows through a
layered network. Each local check reads at most six bits.

## Results

Import `CommunicationComplexity.SBP` for the query results and
`CommunicationComplexity.QMA` for the communication results. The names
below are relative to `CommunicationComplexity`.

* [`SBP.Weight.certificate` and `length_le`](../../CommunicationComplexity/SBP/Weight/Sizes.lean)
  give a total function on $L\le 16384\ell^2m^3$ bits. An honest randomized
  encoding preserves the answer on every promised input for every tape.
  Whenever $6d\le\ell/32$, any $d$ fixed output positions have a joint
  distribution determined by at most $6d$ fixed raw bits. The total
  function has a six-query SBP algorithm of threshold at least $1/(2L)$.
* [`SBP.Weight.query_bounds`](../../CommunicationComplexity/SBP/Weight/Query.lean)
  gives a total function on $N$ bits with six-query SBP threshold at least
  $1/(2N)$. If its AND on two independent copies has an SBP algorithm
  of depth $c$ at any positive threshold, then $N<(2^{20}c)^2 B^3$.
* [`QMA.weight_communication_bounds`](../../CommunicationComplexity/QMA/Weight.lean)
  gives a total function on $N$ bits per party with public-coin SBP cost
  at most $26B$. For every QMA protocol with $a$ proof qubits and $c$
  communicated qubits,
  $N<(2^{35}(a+c+1))^4 B^2$.

Both finite statements use $N\ge2^{256}$ and $B=\lceil\log_2 N\rceil$.
`QMA.weight_bounds` gives a family with SBP cost $O(\log N)$ and QMA
cost $\Omega(N^{1/4}/\sqrt{\log N})$ at every sufficiently large $N$.
`QMA.target_bounds` also derives the three [earlier tradeoffs](SBP_QMA_PLAN.md)
by weakening the length and query budgets. The encoding here specializes
to counting. It leaves the general polynomial grid construction separate.

## A short certificate for the promise

Work in $R=\mathbb Z/2^r\mathbb Z$ for $r=2m+3$. Let $w$ be the raw
Hamming weight. Use two bits $f,e$, an $(m-1)$-bit integer $D$ and a
$2m$-bit integer $H$. Impose
$$
  w=\ell f+e+D+H,\qquad fH_i=H_i \quad (0\le i<2m).
$$
Each bit variable $x$ also satisfies $x^2=x$. In this ring an odd
idempotent is a unit and so equals one. An even idempotent is
nilpotent and so equals zero. Both sides of the weight equation are
strictly below $2^r=8\ell^2$, so the equality holds over the integers.

When $f=0$, all the high bits vanish and $e+D$ covers precisely
$[0,\ell/2]$. When $f=1$, each $w\in[\ell,\ell^2]$ is realized by
$H=w-\ell$ with $e=D=0$. [`domain_iff`](../../CommunicationComplexity/SBP/Weight/Counting.lean)
proves both directions, including $m=1$ when $D$ has zero bits.

Replace each bit variable by the sum of $\ell$ shares in $R$.
Expand the weight equation and each $x_p x_q=x_q$ as a zero sum of
signed products. [`Spec.balanced`](../../CommunicationComplexity/SBP/Weight/System.lean)
proves equivalence with the equations on reconstructed values. All
equations use the same list of $n$ sources, filling unused terms with zero.

| Source | Contribution | What fixes it across all equations |
| --- | --- | --- |
| Raw coordinate $i$ | Raw bit in the weight equation | Bit $i$ |
| Variable $p$ and share index $i$ | Linear term | Share column $i$ |
| Pair $(i,j)$ | Product of two shares | Share columns $i,j$ |

A column consists of the shares at that index for all variables.
The uniform indexing in `Spec.sparse` lets the privacy argument handle
all equations at once.

## Certifying one zero sum

Suppose the source values $a_x$ sum to zero, with positions in
$\mathbb Z/n\mathbb Z$. The honest encoder starts with a uniform
$n\times n$ matrix and [corrects its row sums minus column sums](../../CommunicationComplexity/ArthurMerlin/Parity.lean)
to equal $a$. The matrix is private randomness. The public word only
stores aggregates of the corrected matrix $A$.

Route $A_{x,x+d}$ through position $x+(d\bmod 2^i)$ at layer $i$,
using $0\le d<n$ and $0\le i\le r$. Since $n\le 2^r$, the first and
last totals at $x$ are its row sum and column sum. At each step the
next digit of $d$ determines whether the path stays or moves by $2^i$.
Write $M,S,T$ for the total, staying and moving amounts. The
[network](../../CommunicationComplexity/SBP/Weight/Network.lean) checks
$$
 M_{i,x}=S_{i,x}+T_{i,x},\qquad
 M_{i+1,x}=S_{i,x}+T_{i,x-2^i},\qquad
 M_{0,x}-M_{r,x}=a_x.
$$
Summing over $x$ conserves each layer's total. Thus any passing word
forces $\sum_x a_x=0$, even if it was supplied adversarially.
`network_sound` proves this implication and `network_complete`
constructs passing values for every honest tape.

## Exact privacy

The key to [`hub` and `couple`](../../CommunicationComplexity/SBP/Weight/Routes.lean)
is that a small set of observed nodes has a common destination with
few affected sources. Let $U$ be the observed pairs of layer and
position, ignoring the equation number. For a fixed node and each
displacement $d$ there is exactly one path through the node with that
displacement. Across all $n$ destinations there are $n|U|$ incidences.
Choose a destination $h$ with at most $|U|$ incidences. The set of
sources whose paths to $h$ hit $U$ then has size at most $|U|$.

Let $a,b$ be two zero-sum vectors agreeing at those sources. Translate
the random matrix by the matrix with column $h$ equal to $b-a$ and
all other columns zero. Its divergence is $b-a$, so the encoder's
correction is unchanged. Every changed entry follows a path missing
$U$. This translation permutes the uniform tapes and fixes all three
aggregates at every observed node. The same $h$ and source set work
for each equation.

For $q$ observed operands, direct probes and affected sources together
require at most $2q$ raw coordinates and $3q$ share columns. When
$3q<\ell$, additive sharing lets us change each secret while preserving
every required column. [`private_operands`](../../CommunicationComplexity/SBP/Weight/Privacy.lean)
first permutes the share tapes and then, conditioned on those tapes,
permutes each flow tape. The resulting permutation of the joint tape
space witnesses exact privacy. The raw coordinate set is chosen before
the two promised inputs.

## Boolean checks, size and SBP

[Addition](../../CommunicationComplexity/SBP/Weight/Word.lean) uses $r+1$
carry bits. A cell checks $z+2c'=x+y+c$ and the initial carry is zero.
An endpoint checks a signed product by writing $y=x+bc$, exchanging
the endpoints for a negative term. [Multiplication](../../CommunicationComplexity/SBP/Weight/Multiply.lean)
starts with registers $x,c$, doubles the second and adds it into the
first under control of each bit of $b$. The control bit brings the
[largest check](../../CommunicationComplexity/SBP/Weight/Tests.lean) to six
bits. Every honest trace bit is a function of at most three input
operands, as proved by [`deps_length` and `write_eq`](../../CommunicationComplexity/SBP/Weight/Program.lean).
Thus $d$ bit probes involve at most $3d$ operands. The required
$9d<\ell$ follows from $6d\le\ell/32$ and at most $6d$ raw bits suffice.

There are at most $4m$ variables, $7m$ equations, $6\ell^2$ sources
and $r\le5m$ routing steps. The $O(\ell^2m^2)$ interior additions
need only $O(m)$ extra bits each. The $O(\ell^2m)$ endpoints use
$4(r+1)^2$ extra bits apiece. The two costs have the same order,
$O(\ell^2m^3)$, including the raw bits, shares and network values.

[`compile`](../../CommunicationComplexity/SBP/Weight/Total.lean) defines
the total function to accept when any check fails or $w\ge\ell$.
For $Q$ checks, sample uniformly among the raw coordinates and $\ell$
copies of each check. Accept a sampled one or a failed check. The number
of accepting seeds is $w+\ell\cdot\#\{\text{failed checks}\}$. A yes
input has at least $\ell$ and a no input at most $\ell/2$. This gives
threshold $1/(\ell+Q)\ge1/(2L)$ since $\ell,Q\le L$.

## Passing to input length

The [two-copy witness](SBP_QUERY_PLAN.md) on the raw promise survives
$\lfloor\ell/192\rfloor$ encoded probes. For communication, the
[inner-product lift](SBP_QMA_PLAN.md) with block width $4B+1$ gives
$B\ell\le(2^{26}\cdot6(a+c+1))^2$. The [choice of scale](../../CommunicationComplexity/SBP/Weight/Scale.lean)
ensures $2^{17}B^j\ell^2\le N<2^{23}B^j\ell^2$, where $j=3$ for
queries and $j=4$ for communication. In each case the construction
fits before padding. In the communication case substituting the
bound on $B\ell$ leaves the factor $B^2$ in the final inequality.

## Verification

[Regression checks](../../CommunicationComplexityChecks/Weight.lean)
cover carry propagation, both promise boundaries, the excluded gap,
the budget statements and the axioms of the main results.

```sh
lake build --wfail
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true CommunicationComplexityChecks/Weight.lean
lake env leanchecker -v CommunicationComplexity.SBP.Weight CommunicationComplexity.QMA.Weight
```
