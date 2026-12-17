# Total SBP communication outside QMA

Import `CommunicationComplexity.QMA`. The main results live in
`CommunicationComplexity.QMA`. Proof length $a$ and communication $c$
are measured in qubits. Write $B=\lceil\log_2 N\rceil$, where $N$ is the
number of input bits per party.

## Unconditional results

* [`weight_bounds` and `weight_communication_bounds`](../../CommunicationComplexity/QMA/Weight.lean)
  use the [private weight encoding](SBP_WEIGHT_PLAN.md). They give
  $O(\log N)$ SBP cost and $\Omega(N^{1/4}/\sqrt{\log N})$ QMA cost.
  For every $N\ge 2^{256}$ the SBP cost is at most $26B$ and every
  QMA verifier satisfies $N<(2^{35}(a+c+1))^4B^2$.
* [`exists_inSBP_not_inQMA`](../../CommunicationComplexity/QMA/Separation.lean)
  proves $\exists F,\ \mathrm{SBP.InSBP}(F)\land\neg\mathrm{InQMA}(F)$.
  Each fixed polylogarithmic QMA budget fails at every sufficiently large
  length for the same total family.
* `communication_bounds` gives a total Boolean function at each
  $N\ge 2^{800}$. Its public-coin SBP cost, including the logarithm of
  the inverse threshold, is at most $18B$. Every QMA verifier satisfies
  $N B^{10} < (2^{28}(a+c+1))^{22}$. Thus the QMA cost is
  $\Omega(N^{1/22}(\log N)^{5/11})$.
* `counting_ip` gives the single-copy result at the block width
  $100\lceil\log_2(2L)\rceil$ of the QMA research draft. For the
  [graph certificate](SBP_QUERY_PLAN.md) on $\ell^2$ raw bits, at
  $\ell\ge 2^{30}$, SBP costs at most $5000\lceil\log_2\ell\rceil$ and
  $\ell\lceil\log_2\ell\rceil\le (2^{26}(a+c+1))^2$.

The last two statements use different block widths. In the binary
construction, take $w=4B+1$ and choose a dyadic $\ell$ with
$2^{12}B\ell^{11}\le N < 2^{24}B\ell^{11}$. The encoded length
$L\le224\ell^{11}$ ensures $wL\le N$. Padding preserves both bounds
by local reductions in both directions.

## A bound for other encodings

[`ip_lower`](../../CommunicationComplexity/QMA/InnerProduct.lean)
applies to an $L$-bit total function with an honest randomized encoding
of the counting promise. Each tape gives the correct answer on every
promised word. For every $d$ with $td\le\ell/32$, the joint law of
any $d$ transcript bits must depend on at most $td$ fixed raw bits.
[`Private`](../../CommunicationComplexity/SBP/Privacy.lean) expresses this
by permutations of a finite uniform tape space. The parameter $t\ge1$
can absorb a constant reduction of the privacy budget.

Use ordinary mod-two inner products of width $w$ on the $L$ blocks.
For $1\le b\le\ell$, $6L\le2^b$, $4b+1\le w$ and
$2^{30}t^2\le\ell$, the theorem proves

$$
               b\ell \le \big(2^{26}t(a+c+1)\big)^2 .
$$

[`Encodings.bounds`](../../CommunicationComplexity/QMA/Lengths.lean)
converts size and query bounds at all sufficiently large dyadic scales
to communication bounds at all sufficiently large binary lengths.
With $m=\log_2\ell$, assume $L\le K\ell^p m^j$, SBP query depth
at most $K m^e$ and threshold at least $1/(2L)$, for fixed $K,t$.
If $j+1=p+s$, the conclusion `Bounds (e+1) (2*p) s` gives
SBP cost $O(B^{e+1})$ and $N < C (a+c+1)^{2p} B^s$.

| Theorem | Assumed length | Assumed queries | SBP upper bound | QMA lower bound |
| --- | --- | --- | --- | --- |
| `weight_bounds` | $O(\ell^2 m^3)$ | $O(1)$ | $O(B)$ | $\Omega((N/B^2)^{1/4})$ |
| `packed` | $O(\ell^3 m^3)$ | $O(1)$ | $O(B)$ | $\Omega((N/B)^{1/6})$ |
| `field_grid` | $O(\ell^2 m^4)$ | $O(m)$ | $O(B^2)$ | $\Omega((N/B^3)^{1/4})$ |
| `boolean_grid` | $O(\ell^2 m^5)$ | $O(1)$ | $O(B)$ | $\Omega(N^{1/4}/B)$ |

[`weight_encodings`](../../CommunicationComplexity/QMA/Weight.lean)
proves `Encodings 16384 6 p j e` whenever $p\ge2$ and $j\ge3$.
This supplies all four budgets in the table. The theorem `target_bounds`
gives the last three conclusions unconditionally using the same
counting-specific construction. The names of those rows refer to the
original target parameters.

## Proof

1. [`Run`](../../CommunicationComplexity/QMA/Protocol.lean) describes
   fixed-schedule qubit transmissions. Alice and Bob have arbitrary
   finite local workspaces and a joint unit vector independent of the proof.
   The final contractions include projection onto acceptance.
   [Register blocks](../../CommunicationComplexity/QMA/Registers.lean)
   are contractions. Summing the two basis contributions coherently
   at each transmission yields $2^c$ paths. `Run.protocol` and
   `Run.protocol_flip` allow either party to receive the proof.
   [`Verifier.correct_iff`](../../CommunicationComplexity/QMA/Acceptance.lean)
   relates unit-vector acceptance with completeness $2/3$ and soundness
   $1/3$ to the eigenvalues of the Gram effect $E$.
   The lower bound covers the larger [expanded model](../../CommunicationComplexity/QMA/Verifier.lean)
   `HasQMAProtocol`, which permits any commuting local contractions with
   the stated spectral bounds.
2. [`trace_matrix`](../../CommunicationComplexity/QMA/Trace.lean) uses
   $A=\operatorname{Tr}((3E)^k)$ for $k=32(a+1)$. It is nonnegative,
   is at most $2^a 3^k$ everywhere, is at least $2^k$ on yes inputs and
   is at most $2^a$ on no inputs. Expanding intermediate proof indices
   gives a [factorization](../../CommunicationComplexity/QMA/Factor.lean)
   with each squared norm bounded by $2^{6k(a+c+1)}$. This pays for
   the witness indices at each power. It suffices for a combined cost
   bound and leaves the sharper asymmetric product bound of the draft open.
3. Fix one Alice coordinate to one. This leaves a [balanced gadget](../../CommunicationComplexity/QMA/Gadget.lean)
   with $4b$ inner product coordinates and an independent Bob bit.
   Row orthogonality and [Cauchy–Schwarz](../../CommunicationComplexity/QMA/Correlation.lean)
   bound each Fourier coefficient on $S$ by $2^{6k(a+c+1)-2b|S|}$.
   For $d=\lfloor6k(a+c+1)/b\rfloor+1$ and $6L\le2^b$,
   [truncation](../../CommunicationComplexity/QMA/Truncation.lean)
   introduces at most one unit of additive error. The full Fourier sum
   equals an average over the gadget fiber. When $td\le\ell/32$,
   averaging retained terms over the private tape gives a sum of tests
   on at most $td$ raw bits each. Its values in the promise gap can
   have either sign.
4. [`Low.growth`](../../CommunicationComplexity/QMA/Degree.lean)
   controls a degree-$D$ sum $g$ of local tests. If $|g|\le H$ through
   weight $D$, then $|g(u)|\le3^{|u|}H$ everywhere. Fixing the first
   bit to zero preserves the degree, and the first difference reduces
   the degree by one. The two terms in this decomposition give the
   factors one and two in the induction. Averaging $g$ at independent
   Bernoulli bias $p$ produces a polynomial $P$ of degree at most $D$.
   [Exponential moments](../../CommunicationComplexity/QMA/Smoothing.lean)
   control the contribution of the missing weights. For $k\le\ell$,
   the resulting intervals satisfy
   $|P(p)|\le4\cdot2^a$ if $4096\ell p\le1$, and
   $2^k/2\le P(p)\le4\cdot2^a3^k$ if $\ell p\ge32$.
5. With $s=32/\ell$, form
   $R(\cosh u)=P(s e^u)P(s e^{-u})$. Pairing coefficients gives the
   [Chebyshev expansion](../../CommunicationComplexity/QMA/Hyperbola.lean)
   with basis $T_{i-j}$, hence $\deg R\le\deg P$.
   At one the value is at least $(2^k/2)^2$. On
   $[131072,\ell/64]$ its magnitude is at most $16(2^a)^2 3^k$.
   Chebyshev extremality contradicts these inequalities if
   $\deg P\le r(a+1)$ and $2^{30}r^2\le\ell$ for $r\ge1$.
6. [`lower_bound`](../../CommunicationComplexity/QMA/LowerBound.lean)
   takes $r=\lfloor\sqrt{\ell/2^{30}}\rfloor$. The degree inequality
   gives $r(a+1)<td$. When truncation exceeds the privacy budget,
   $td>\ell/32$ already gives the desired bound. The remaining case
   $k>\ell$ follows directly from the proof length.

## Verification

[The checks](../../CommunicationComplexityChecks/QMA.lean) guard the
axiom lists for the main theorems and test coherent interference, IP
parity and the unconditional statements.

```sh
lake build --wfail
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true CommunicationComplexityChecks/QMA.lean
lake env leanchecker -v CommunicationComplexity.QMA
```
