# Total SBP communication, intersection and MA

Import `CommunicationComplexity.SBP`. The main statements are in
`CommunicationComplexity.SBP`. They concern total Boolean functions on
two $N$-bit strings, with the same input length for Alice and Bob.

For the single-copy QMA lower bound with the shorter
[private weight encoding](SBP_WEIGHT_PLAN.md), see the
[inner-product lifting proof](SBP_QMA_PLAN.md). The two-copy
communication results here use the graph certificate and index gadget.

* [`communication_not_closed_under_intersection`](../../CommunicationComplexity/SBP/CommunicationClasses.lean)
  gives two families $F,G$ in SBP whose pointwise conjunction is outside SBP.
* [`exists_inSBP_not_inMA`](../../CommunicationComplexity/SBP/CommunicationClasses.lean)
  gives a family in SBP outside the library's `ArthurMerlin.InMA`.
  The joint theorem `communication_hard_family` uses the same $F$ in
  both statements. Each fixed polylogarithmic budget fails at every
  sufficiently large length.
* [`communication_bounds`, `communication_separation` and `communication_total_cost`](../../CommunicationComplexity/SBP/Communication.lean)
  give finite bounds for every $N\ge 2^{465}$. Write
  $F^\wedge((x,x'),(y,y'))=F(x,y)\land F(x',y')$.

| Problem | Bound |
| --- | --- |
| SBP on either $F$ or $G$ | At most $6\lceil\log_2 N\rceil$ bits |
| SBP on $F\land G$ or $F^\wedge$, with cost $k$ | $N<(64k)^{55}$ |
| MA on $F$, with proof length $a$ and verification cost $c$ | $N<(4736(a+1)(c+1))^{55}$ |
| MA on $F$, combined cost | $N<(35(a+c+2))^{110}$ |

[The SBP model](../../CommunicationComplexity/SBP/Basic.lean) uses finite
public coins. A cost bound $k$ allows $c$ bits of worst-case communication
on supported seeds and a common threshold $\alpha\ge 2^{-b}$ with $b+c\le k$.
Acceptance is at least $\alpha$ on yes inputs and at most $\alpha/2$ on
no inputs. [MA](../../CommunicationComplexity/ArthurMerlin/Basic.lean) uses a
proof sent before the verifier's coins and error at most $1/3$.
The family and binary encodings are chosen noncomputably. Local running time
is unrestricted.

## A direct index lifting argument

The [query proof](SBP_QUERY_PLAN.md) supplies a total function on $L$ bits,
a depth-four tree of threshold at least $1/(2L)$ and a witness of width
$d=\lfloor\ell/32\rfloor$. Its yes and no laws on two copies satisfy

$$
  \mathbb E_1 g \le \tfrac{36}{25}\mathbb E_0 g
$$

for every nonnegative $g$ reading at most $d$ fixed bits per copy.
The lifting argument uses this witness directly. All its estimates are
proved in Lean.

Put $n=2L$, $q=64n$, $R=8q^4$ and $M=256R$. Alice holds $n$ addresses
$x_i\in[M]$ and Bob holds $n$ independent rows of $M$ bits in the uniform
input distribution. The gadget selects $y_i(x_i)$ in row $i$. For a fixed
target word $z$ define the likelihood on rows $S$ by

$$
  H_S(x,y)=\prod_{i\in S} 2\,[y_i(x_i)=z_i].
$$

For each $x$, the full likelihood $H_{[n]}$ has mean one over Bob's
uniform table and vanishes unless the selected word is $z$. Weighting
uniform pairs by it gives uniform preimages of $z$. In Lean, `Index.rect`
uses the sum over Alice and an average over Bob. Below we divide by $M^n$
to express rectangle probabilities.

### Extracting a cell

For a rectangle $A\times B$, consider the addresses $A_{T,a}$ in $A$
agreeing with $a$ on $T$. [`Index.cell`](../../CommunicationComplexity/SBP/Cells.lean)
maximizes $R^{|T|}|A_{T,a}|$. If $|A|>M^n/256^d$, then $|T|<d$ since
the maximum is at least $|A|$ and at most $M^n/256^{|T|}$.
In the maximizing cell $D=A_{T,a}$, every pattern on $s$ other rows
occurs at most $|D|/R^s$ times. Otherwise adjoining those rows to $T$
would improve the maximum. Call $D$ spread on $U=[n]\setminus T$.

### Concentration on the free rows

For disjoint $S,V\subseteq U$, expose the table on $S$ and prescribe
addresses $v$ on $V$. Track the normalized count

$$
  Z=\frac{R^{|V|}}{|D|}\sum_{x\in D_{V,v}}H_S(x,y).
$$

Its initial value at $S=\varnothing$ is at most one. Exposing a fresh
row $i$ changes $Z$ by a sum of independent uniform signs with weights
$w_j$. The weights sum to the old value of $Z$, and $Rw_j$ is the
corresponding old count with $x_i=j$ prescribed as well.

If the old count and its $M$ refinements are each within $|S|/q$ of
their initial values, then $\sum_j w_j\le 2$ and $Rw_j\le 2$.
[`Index.row_tail`](../../CommunicationComplexity/SBP/RowTail.lean)
bounds the chance of a change exceeding $1/q$ in absolute value by
$2\cdot 2^{-q^2}$. It uses $\cosh t\le\exp(t^2/2)$ and
$\sum_j w_j^2\le 4/R$.

[Induction on the exposed rows](../../CommunicationComplexity/SBP/Table.lean)
bounds the failure probability for each prescribed pattern by
$(M+3)^{|S|}2^{-q^2}$. Take $V=\varnothing$ and $S=U$. The normalized
count is within $1/64$ of one except on this small event.
Even bounding both the count and the fixed-row likelihood by $2^n$
on the exceptional event contributes at most $256^{-n}$ in expectation.

### From rectangles to protocols

On the cell $D$, the fixed-row likelihood is always $H_T(a,y)$.
Consequently [`Index.cell_bounds`](../../CommunicationComplexity/SBP/Cells.lean)
approximates the rectangle probability conditional on $x\in D$ by
$g(z)=\mathbb E_y[1_B(y)H_T(a,y)]$ with multiplicative factors
$63/64,65/64$ and additive error $256^{-n}$. This is a nonnegative
function of the bits in $T$. The query comparison applies, since
$|T|<d$, and $(65/63)(36/25)<7/4$.

Remove $D$ and iterate. Each cell's error is weighted by its share
of Alice's inputs. The final remainder has mass at most $256^{-d}$.
For $d\le n$, [`Index.rectangle`](../../CommunicationComplexity/SBP/Rectangles.lean)
therefore gives the bound

$$
  \Pr_1[A\times B]\le\tfrac74\Pr_0[A\times B]+4\cdot256^{-d}.
$$

[`Index.cost`](../../CommunicationComplexity/SBP/Lifting.lean)
sums over at most $2^c$ accepting leaves and averages over the public coins.
The SBP gap forces $\alpha\le (7/4)(\alpha/2)+4\cdot2^c/256^d$.
Using $\alpha\ge 2^{-b}$ gives $8d\le b+c+5$.

## Encoding and MA verification

[`Index.upper`](../../CommunicationComplexity/SBP/Simulation.lean) simulates
each query with an address and a response bit. The seed law and threshold
are unchanged. The two local input spaces, each containing both copies, fit
in $2ML=2^{40}L^5\le 2^{80}\ell^{55}$ bits per party.
[`binary_copies`](../../CommunicationComplexity/SBP/Simulation.lean) decodes
every string and uses one projection per function. Independent inputs to
the first projection can also realize both copies by swapping their order.

Choose $\ell$ as the largest power of two with $2^{80}\ell^{55}\le N$.
Then $\ell\ge128$ and $N<2^{135}\ell^{55}$. The lower bound
$8\lfloor\ell/32\rfloor\le k+5$ implies $\ell\le8k$.
This proves the stated exponent for the four-bit encoding with index
tables. The separate [QMA proof](SBP_QMA_PLAN.md) uses inner-product
lifting on a single copy of the same four-bit encoding. The packed and
grid encodings remain open in Lean.

[`HasMAProtocol.sbp_copies`](../../CommunicationComplexity/SBP/MerlinArthur.lean)
amplifies verification with a fixed proof to error at most $2^{-2a-3}$.
Guessing the proof uniformly gives yes probability at least $2^{-a-1}$
and no probability at most $2^{-2a-3}$. Independent trials on the two
copies then give SBP with threshold $2^{-2a-2}$ and total cost at most
$74(a+1)(c+1)$. Substituting into the two-copy lower bound gives the
MA product bound.

## Verification

[The checks](../../CommunicationComplexityChecks/SBP.lean) include
guarded axiom reports and examples for the gadget, pair ordering and
class statements. From the project root run

```sh
lake build --wfail
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true CommunicationComplexityChecks/SBP.lean
```
