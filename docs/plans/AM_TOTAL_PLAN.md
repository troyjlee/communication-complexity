# Total AM versus MA

Import `CommunicationComplexity.ArthurMerlin`. The separation is proved for
total Boolean functions on pairs of equal-length bit strings. All theorem
names below are in `CommunicationComplexity.ArthurMerlin` unless noted.

* [`exists_inAM_not_inMA`](../../CommunicationComplexity/ArthurMerlin/Classes.lean)
  gives one family in AM and outside MA. For this same family,
  `eventually_hard_family` rules out each fixed polylogarithmic MA budget
  at every sufficiently large input length.
* [`total_separation`](../../CommunicationComplexity/ArthurMerlin/Separation.lean)
  gives a function for every $N\ge 2^{1524}$ bits per party. AM has perfect
  completeness, soundness error at most $1/4$ and certificate length at most
  $3\lceil\log_2 N\rceil$. Every MA protocol of error at most $1/3$ with $a$
  proof bits and $c$ communication bits satisfies
  $N<(256(a+c+2))^{36}$. Thus $a+c>N^{1/36}/256-2$.
* In the same file, `total_discrepancy` retains the distribution on the
  final inputs. Its rectangle discrepancy is at most $2^{-d}$ with
  $N<2^{228}d^{18}$. The resulting `total_product_bound` gives
  $N<2^{228}(13(a+1)(c+1))^{18}$. In particular, if the proof has constant
  length, the verification alone costs $\Omega(N^{1/18})$ bits.
* `total_bounds` states all of the above for a single function: the AM
  protocol, the discrepancy bound and both MA bounds.
* [`Rows.Certificate.finite_bounds`](../../CommunicationComplexity/ArthurMerlin/Construction.lean)
  gives the bound before choosing the parameters. Its hypotheses are purely
  numerical.

In [the communication model](../../CommunicationComplexity/ArthurMerlin/Basic.lean)
finite public randomness is free. In AM the proof follows the random seed and
names an accepting rectangle. In MA it precedes the seed and selects a
public-coin verifier with arbitrary interaction. Both classes in the family
statement allow any fixed polylogarithmic cost and error at most $1/3$.
The family is chosen noncomputably. The theorem concerns communication and
makes no local running time claim.

The [interactive formulation](../../CommunicationComplexity/ArthurMerlin/Verifier.lean)
uses the library's public-output protocol trees in both models.
`total_separation_verifier` gives AM with a $3\lceil\log_2 N\rceil$-bit
proof and two bits of verification. Each party announces membership in
its side of the chosen rectangle. Conversely, a proof and accepting
transcript index one accepting rectangle. The theorem
`inAM_iff_verifier` proves that counting both the proof and all player
communication gives the same class.

## Finite reduction

The generic reduction is [`Rows.Layout.binary_bounds`](../../CommunicationComplexity/ArthurMerlin/Bitstrings.lean).
Fix a target log inverse discrepancy $d$ and write $D=2(d+2)$. There
are $m>0$ rows of $k$ bits. A string of length $l$ holds the data and
a transcript, with $s$ tests each reading $q$ bits. Padding a test by
repeating a position is allowed. Define the total answer to be one
if any test fails or every row is nonempty.

The transcript must have three properties.

1. **Soundness.** Every string passing the checks has either all rows
   nonempty or at most a quarter of them nonempty.
2. **Honesty.** On promised data the encoder returns the correct data
   and a passing transcript with probability one.
3. **Privacy.** The expected sign of each parity on at most $D$ encoded
   bits is a bounded function of at most $D$ fixed raw data bits on
   promised inputs.

For a positive index width $M$ and a bit length $N$, assume

$$
 k\ge512D^2,\qquad
 m\ge D\lceil\log_2(l+1)\rceil+d+1,\qquad
 (d+2)M\ge12l,\qquad N\ge Ml .
$$

Then there is a total function on two $N$-bit strings with the following bounds.

* AM uses $m$ public seeds and at most $sM^q+kM$ accepting rectangles
  per seed. Completeness is perfect and soundness error is at most $1/4$.
  The bit cost is the ceiling of the binary logarithm of the rectangle budget.
* Every MA protocol of error at most $1/3$, with $a$ proof bits and
  $c$ bits of interactive verification, satisfies $4d\le13(a+c+2)^2$.

The general [discrepancy bound](../../CommunicationComplexity/ArthurMerlin/Discrepancy.lean)
gives the stronger $d\le13(a+1)(c+1)$. All proofs are compared under the
original distribution. A public-coin verifier may behave arbitrarily on
yes inputs for which its particular proof is unsuitable.

## Checked reduction

| File under [ArthurMerlin](../../CommunicationComplexity/ArthurMerlin) | Main step |
| --- | --- |
| Basic, Discrepancy | The two quantifier orders, fixed-proof amplification, and the discrepancy lower bound for MA |
| Totalization, Rows | Certify a violation or a one in a uniformly sampled row |
| RowLaws, ProductRows | Split the dual witness for OR at error $255/512$, of degree $\lfloor\sqrt{k/512}\rfloor$ (`ApproxDegree.exists_dualWitness_OR_sqrt`), take independent rows, and bound the no tail by $2^{-m}$ |
| Transcript, Simulation | Bound each signed parity correlation by that tail. A permutation coupling gives a bounded simulator |
| LowDegree, IndexLift | Remove low-degree Walsh coefficients in $\ell_1$ and apply the one-pointer instance of the library's pattern-tensor theorem |
| Reduction, Bitstrings | Bound the number of small supports by $(l+1)^D$ and encode the two alphabets on equal-length strings |
| Parity, Network, Probes | Check sum constraints locally and couple the entire collection of shares and graph tapes |

The index lift gives Alice an address and Bob a table for each bit. It keeps
the AM certificate for each bit small. It increases the input length compared
with masked inner product but suffices for a polynomial gap. The AM proof
works for any gadget with a finite Alice alphabet.

`CommunicationComplexity.DiscBound.map_reduction` pushes the distribution
forward under the local maps. Every rectangle pulls back to a rectangle,
and the signed weight is preserved on the support of the source distribution.
This is why the discrepancy bound survives the final binary encoding,
including the padding.

The no data are sampled without conditioning. On exceptional no data the
encoder may return any string. An expectation difference of at most two on
that event costs at most its probability in the equal mixture. This avoids
any assumption about an honest proof outside the promise.

## A private certificate for the row promise

[PromiseWitness](../../CommunicationComplexity/ArthurMerlin/PromiseWitness.lean)
uses a flag $f$, a selector $p_{ij}$ per cell, and one bit $w_{ib}$ per row
and slot $b\in[\lfloor m/4\rfloor]$. For data $u$, impose over $\mathbb F_2$

$$
  \sum_j u_{ij}p_{ij}=f,\qquad
  u_{ij}\left(\sum_b w_{ib}+1+f\right)=0,\qquad
  w_{ib}w_{i'b}=0\quad(i\ne i').
$$

If $f=1$, every row contains a one. If $f=0$, every hit row occupies an
odd number of slots, and distinct rows have disjoint slot supports. Taking
one occupied slot per hit row gives an injection. Conversely, pick one hit
per row in the full case, or assign one distinct slot to each hit row in
the sparse case. In both cases set the unused variables to zero.

The flag alone distinguishes the two cases, so exposing it would invalidate
privacy. [Terminals](../../CommunicationComplexity/ArthurMerlin/Terminals.lean)
replaces each witness bit by the XOR of $t>2D$ shares. Expanding a product
uses every pair of shares. Each equation becomes a zero-sum list in which
each term reads at most one raw bit and two shares.

[Packing](../../CommunicationComplexity/ArthurMerlin/Packing.lean) gives
each list a complete directed graph with one vertex per term. Each vertex
stores prefix sums of outgoing minus incoming edge values. The tests check
the initial zero, each update against a pair of opposite edges, and the last
prefix against the term. Each test reads at most four bits. Summing the last
prefixes cancels every edge, so passing every test proves the original
equations after reconstructing the wires.

[Encoding](../../CommunicationComplexity/ArthurMerlin/Encoding.lean)
samples shares and edge values, correcting the divergences to the terms.
To compare two encodings, charge an edge probe to an endpoint and a prefix
probe to its vertex. A direct probe charges just its own data bit or share.
For any $D$ probes this involves at most $D$ raw bits and at most $2D$
share indices per wire. When the charged raw bits agree, a permutation of
the share tapes changes an untouched share of each wire, preserving all
charged terms. A second permutation, conditional on the shares, reroutes
the divergence corrections through an untouched vertex in each graph.
This preserves the observed edges and prefixes. The argument handles
repeated uses of the same wire in different equations.

## Counting and padding

Write $h=\lfloor m/4\rfloor$. The layout has $w=1+mk+mh$ wires,
$j=m+mk+m^2h$ equations, and $V=t+kt+ht+t^2+1$ vertices per equation,
with zeros padding shorter lists. Its bit and test counts are

$$
 l=mk+wt+jV(2V+1),\qquad s=jV(V+2).
$$

[Sizes](../../CommunicationComplexity/ArthurMerlin/Sizes.lean) and
[Separation](../../CommunicationComplexity/ArthurMerlin/Separation.lean)
choose $b=2^p$ with $p=\lfloor(\lfloor\log_2 N\rfloor-120)/108\rfloor\ge13$,
and take

$$
 d=b^6,\quad m=b^7,\quad k=2^{15}b^{12},\quad
 t=16b^6,\quad M=2^{62}b^{51}.
$$

Both $l$ and $s$ are at most $2^{58}b^{57}$. This yields
$Ml\le 2^{120}b^{108}\le N<2^{228}b^{108}$ and $sM^4+kM\le N^3$.
Combining the upper bound on $N$ with $4b^6\le 13(a+c+2)^2$ gives
the claimed exponent. The large threshold makes the row inequality
and padding uniform over all larger lengths.

## Checking the result

`lake build --wfail` includes the [examples and guarded axiom reports](../../CommunicationComplexityChecks/ArthurMerlin.lean).
After building, run the checks directly with

```sh
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true CommunicationComplexityChecks/ArthurMerlin.lean
```
