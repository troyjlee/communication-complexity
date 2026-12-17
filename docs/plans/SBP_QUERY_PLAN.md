# Total SBP query complexity and intersection

Import `CommunicationComplexity.SBP`. The theorems below live in
`CommunicationComplexity.SBP`. The [communication proof](SBP_COMMUNICATION_PLAN.md)
lifts the total query witness to a two-party problem and derives the MA lower bound.

## Main results

* [`not_closed_under_intersection`](../../CommunicationComplexity/SBP/Classes.lean)
  gives two families of total Boolean functions on the same variables.
  Each is in `InQuerySBP` and their pointwise conjunction is outside it.
  The functions apply the same test to disjoint blocks.
* [`Weight.query_bounds`](../../CommunicationComplexity/SBP/Weight/Query.lean)
  uses a [private encoding of the weight](SBP_WEIGHT_PLAN.md) for every
  $N\ge 2^{256}$ bits per block. Six queries suffice with threshold at least
  $1/(2N)$. For the AND of two copies, every SBP depth $c$ satisfies
  $N<(2^{20}c)^2\lceil\log_2 N\rceil^3$ at any positive threshold.
* [`Counting.total_separation`](../../CommunicationComplexity/SBP/Padding.lean)
  gives a function for every $N\ge224\cdot8^{11}$ bits per block. Four queries
  suffice with threshold at least $1/(2N)$. If a depth-$c$ SBP tree computes
  the conjunction on two blocks then $N<(64c)^{11}$. This implies
  $c>N^{1/11}/64$ for **every** positive threshold.
* [`Counting.query_separation`](../../CommunicationComplexity/SBP/Certificates.lean)
  gives the raw promise result at every integer scale $\ell\ge8$. A single
  copy on $m=\ell^2$ bits takes one query with threshold $1/\ell$.
  The AND of two independent copies takes more than $\lfloor\ell/32\rfloor$
  and at most $2\ell$ queries.

[`Basic.lean`](../../CommunicationComplexity/SBP/Basic.lean) defines SBP
using the library's finite seed distributions, deterministic adaptive
decision trees and interactive communication protocols. On every promised
yes input the acceptance probability must be at least the same $\alpha>0$.
On every promised no input it must be at most $\alpha/2$. Query cost is
the worst-case depth on supported seeds. Communication cost additionally
pays $b$ bits for a threshold $\alpha\ge2^{-b}$. The query class uses
polylogarithmic depth in the actual number of variables, including both
blocks in the conjunction.

## A fixed-weight witness

The raw promise accepts weight at least $\ell$ and rejects weight at most
$\lfloor\ell/2\rfloor$. Sampling a uniform coordinate gives the single-copy
algorithm. Guessing $\ell$ one-positions per copy gives the two-copy upper
bound by [`of_certificates`](../../CommunicationComplexity/SBP/Certificates.lean).

For the lower bound, take uniform distributions $Y,L,H$ on strings of
weights $\ell,\lfloor\ell/2\rfloor,4\ell$ respectively. Use
$\mu_1=Y\times Y$ and $\mu_0=(L\times H+H\times L)/2$. Both are
supported entirely on the desired labels. There is no conditioning
on tail events.

Fix an assignment $A$ on $s$ positions. On a weight-$k$ slice write
$w=k$ for an extension by a one and $w=m-k$ for a zero. For a fresh
coordinate let $A'$ specify that bit as well. Exchangeability gives

$$
 (w-s)\Pr[A]\ \le\ (m-s)\Pr[A']\ \le\ w\Pr[A].
$$

Indeed, summing extensions over all coordinates gives $w$ times the
old mass. At most $s$ copies of that mass come from the specified
coordinates. All other terms are equal by swapping positions. This
argument in [Slices](../../CommunicationComplexity/SBP/Slices.lean)
also covers impossible assignments.

For $s\le\lfloor\ell/32\rfloor$, a one has at least $\ell/3$ available
positions on $L$ and $3\ell$ on $H$, compared with at most $\ell$ on $Y$.
For a zero both extreme slices have at least $m-5\ell$ available
positions. Setting $\rho=1-5/\ell$, induction on $s$ gives

$$
  \big(\tfrac56 Y(A)\big)^2 \le \big(\rho^sY(A)\big)^2 \le L(A)H(A).
$$

The first inequality uses $\rho^s\ge1-5s/\ell\ge5/6$.
[Geometric](../../CommunicationComplexity/SBP/Geometric.lean) proves
the estimate. Multiply it for two assignments and apply the
arithmetic–geometric mean inequality to the two cross terms. Summing
over assignments gives, for every nonnegative $g$ depending on at most
$\lfloor\ell/32\rfloor$ fixed coordinates in each block,

$$
  \mathbf E_{\mu_1} g \le \tfrac{36}{25}\mathbf E_{\mu_0}g .
$$

[Marginals](../../CommunicationComplexity/SBP/Marginals.lean) proves
this comparison. [Witness](../../CommunicationComplexity/SBP/Witness.lean)
sums it over accepting paths of adaptive trees and then over the coins.
The SBP gap would force $\alpha\le(36/25)\alpha/2$, a contradiction.

## Removing the promise

[Allocation](../../CommunicationComplexity/SBP/Allocation.lean) gives
two certificates over $\mathbb F_2$, selected by a hidden flag $f$.
Let $u$ be the raw string. For requests $a\in[\ell]$, positions
$i\in[m]$ and slots $b\in[\lfloor\ell/2\rfloor]$, require

$$
 \sum_i u_i p_{ai}=f,\qquad
 p_{ai}p_{a'i}=0\ (a\ne a'),\qquad
 u_i=1\implies\sum_b w_{ib}=1-f,\qquad
 w_{ib}w_{i'b}=0\ (i\ne i').
$$

When $f=1$ each request can select a distinct one. When $f=0$ each
one can be assigned a distinct slot. Conversely either injection supplies
a valid certificate. [Equations](../../CommunicationComplexity/SBP/Equations.lean)
expands each wire into $\ell$ XOR shares and delegates the local sum
checks to the [Arthur–Merlin graph encoding](../../CommunicationComplexity/ArthurMerlin/Packing.lean).

The total function accepts if **any** four-bit check fails or if the raw
weight is high. For $s$ checks the algorithm samples uniformly among all
$\ell^2$ raw positions and $\ell$ copies of each check. One failure
already supplies $\ell$ accepting seeds. If every check passes the number
of accepting seeds equals the raw weight. This proves the threshold
$1/(\ell+s)$ in [LocalChecks](../../CommunicationComplexity/SBP/LocalChecks.lean)
and [Total](../../CommunicationComplexity/SBP/Total.lean).

For the lower bound, independently encode the two raw strings with
uniform tapes. A probe can charge one raw position and two share
indices per wire. The tape permutations of
[`couple_on_of_probes`](../../CommunicationComplexity/ArthurMerlin/Probes.lean)
work because $2\lfloor\ell/32\rfloor<\ell$.
[`Witness.encode`](../../CommunicationComplexity/SBP/Privacy.lean) proves
that averaging a local test over the tapes preserves the comparison
factor exactly. This step cannot tolerate an additive error independent
of the SBP threshold.

[Sizes](../../CommunicationComplexity/SBP/Sizes.lean) bounds the number
of wires, equations and vertices per equation by $3\ell^3,4\ell^5,5\ell^3$.
There are at most $224\ell^{11}$ encoded bits and at most as many tests
as bits. Padding to any larger target $N$ uses the largest scale for
which $224\ell^{11}\le N$. The resulting exponent reflects this choice
of encoding. The communication proof uses the witness at this length
before query padding. The [QMA proof](SBP_QMA_PLAN.md) uses the same
certificate and privacy at every smaller support size. Its stronger
exponents for packed and grid encodings are conditional on those constructions.

## Verification

The default Lake build includes
[boundary examples and guarded axiom reports](../../CommunicationComplexityChecks/SBP.lean).
Run

```sh
lake build --wfail
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true CommunicationComplexityChecks/SBP.lean
```
