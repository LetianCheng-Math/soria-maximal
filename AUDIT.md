# Proof audit · 20 December 2026

**Text checked** · [Original draft, commit 348e67b](https://github.com/LetianCheng-Math/soria-maximal/blob/348e67b3862803b149292d7ba9c8666661ea9c31/paper.pdf) · [Revised draft](paper.pdf)

**Finding.** I found no gap that changes the statement of Theorem 1 for Lebesgue measure. The main points requiring care are the fixed path, the exact range of the stopped identity, and the range of orthogonality. The revision supplies the missing intermediate computations and two examples showing what goes wrong if those restrictions are dropped. The checks below are a self-audit. Independent peer review is still outstanding.

## 1. Inputs to the energy estimate

Each depth vector selects an initial segment in each string. Two selected sets therefore differ in disjoint groups of strings. Order the sets by the last bit on which they differ. By the sign hypothesis the lost bits all precede the gained bits. A stable move to the front can never undo a previous exchange, since the two targets causing those exchanges would violate this comparison. The path depends only on the chosen depths.

The entropy argument uses independent fair bits. The exchange parent $S$ contains neither new bit. Given its values, the four children have equal measure. The row and column means are precisely the two intermediate conditional means. In the four entries, the mixed difference has values $z,-z,-z,z$.

For $m\le1$, the two shifted determinants recover $z$ by subtraction. For $m>1$, the squared truncated difference vanishes. The right side remains nonnegative by the relative entropy identity. In particular the estimate survives integration over **all** parent atoms. Dropping some of the entropy gaps on the right before telescoping would need its own justification.

## 2. Weight direction and the initial terms

Write $w_a=d-i(a)$. Under $ab\to ba$, the marginal at $a$ increases by $B_{ab}$, and the marginal at $b$ decreases by the same amount. The net change is

$$
(w_a-w_b)B_{ab}=(i(b)-i(a))B_{ab}\ge B_{ab}.
$$

The potential starts nonnegative. Its upper bound is $(d-1)(H(\mathrm{all})-H(\varnothing))$, which loses no factor involving the number of bits. This proves (6) after multiplying by 864.

There is an independent check of (7) without differentiation of the entropy. For a child $x$ and parent $m$ with $0\le m\le1$ and $0\le x\le2m$, put $L(u,v)=u\log(u/v)-u+v$. The square-root estimate in Lemma 4 gives

$$
(x-m)^2\le 10L(x+1,m+1),\qquad
(x-m)^2\le 14L(x+2,m+2).
$$

Indeed $(\sqrt u+\sqrt v)^2\le2(u+v)$. Since $1/10+1/14\ge1/6$, summing the two losses bounds $(x-m)^2/6$. The two children have opposite deviations from their parent. Averaging the losses gives exactly the Jensen gap. If $m>1$, use nonnegativity of both losses. This is the route in [SoriaLocal.lean](SoriaLocal.lean).

## 3. A second derivation of (8) using Walsh characters

On the finite cube let $\chi_U(x)=(-1)^{\sum_{a\in U}x_a}$. The characters form a basis by orthogonality. Averaging over all bits outside $T$ keeps precisely the characters with $U\subseteq T$.

For a nonempty $U$, its coefficient in the telescoping sum along a word is carried by the **last** bit of $U$ in that word. Exchanging $ab$ with parent $S$ transfers that coefficient from $b$ to $a$ exactly when $\{a,b\}\subseteq U\subseteq S\cup\{a,b\}$. Those are exactly the characters retained in the mixed difference.

Fix a prefix $T$ of the final word of interest. A past exchange can transfer a coefficient out of $T$, and can never transfer one into $T$. Indeed the latter would require $a\in T$, $b\notin T$ with $b$ preceding $a$ in the final word. Thus every coefficient that begins inside and ends outside is subtracted exactly once. The constant character contributes the root mean. This recovers (8) independently of the incremental argument.

A pair with $a<b$, $a\notin T$, $b\in T$ is already reversed at $T$. No future exchange can involve this ordered pair. This is what allows the full-path array in Section 6. The argument is independent of the sample point.

## 4. Stopping is pointwise

The initial word is inspected from the empty prefix to the full word. An exchange changes exactly one prefix as a set. Its parent was seen strictly earlier. At the first crossing every parent actually needed in (8) passed its test, including the parent of the current exchange. The cutoffs can therefore be inserted term by term. No martingale stopping theorem for this sequence of tests is required.

The following three tempting extensions fail. Take two fair bits in initial order $a,b$ and $f(1,1)=3$ with all other values zero.

| Modification | Exact failure |
| --- | --- |
| Insert the whole event of no previous crossing into each mixed difference | Its mean in $a$ at $b=0$ becomes $3/8$. |
| Use (9) after the first crossing | At $(1,1)$ the full prefix has value $3$ while the truncated right side is $3/2$. |
| Assume different groups are orthogonal | After replacing $f$ by $f/2$, the initial term and the mixed term have $\mathbb E[D_b Z_{ab}]=9/64$. |

The first two examples concern the original function. None contradicts (9) at the first crossing. [audit.py](audit.py) computes all three with rational arithmetic.

## 5. Maxima and the dimension constant

A bit at position $p$ is invisible before level $p$. The cutoff omits this bit. Flipping it negates the difference, which depends on no later bit of the same string. Averaging over that string therefore either kills the term or fixes it. The same holds in the second coordinate of a mixed term. This gives the projections used in Section 6 and orthogonality within each block, even if other strings are revealed in varying amounts.

For depth $r$ in string $i$ and $s$ in string $j$, the mixed sum has $p>r$ and $q\le s$. Applied to the block total $Z$, the operator is $(1-E^i_r)E^j_s$. Its absolute value is at most $M_j Z+M_i(M_j Z)$, where $M_i g=\max_r E^i_r |g|$. The two terms have norms at most $2\|Z\|_2$ and $4\|Z\|_2$. These bounds apply simultaneously for every depth. The random choice of crossing depth creates no extra conditioning.

Put $m_d=d(d+1)/2$. Cauchy–Schwarz between the $m_d$ maxima, followed by (6) and (7), gives

$$
\mathbb EB^2\le m_d\big(24+31104(d-1)\big)\mathbb E\Phi(f).
$$

For mean at most $1/2$, apply Chebyshev at $1/2$ and then $\Phi\le2\Psi$. The larger-mean case costs at most $2\mathbb E\Psi(f)$. Thus $8m_d(24+31104(d-1))$ is an admissible constant in (2) for $d\ge1$.

## 6. Euclidean transfer and sharpness

The prescribed dyadic length is independent of position. It is nondecreasing in the original length, so zeros stay zero and strict comparisons can collapse but cannot reverse individually. The shifts give nested grids even at negative exponents. The closure of an interval of length at most a quarter of the prescribed length can meet endpoints from at most one grid.

Use half-open cells and normalized measure on each top cube. The dyadic averages on that cube are conditional means of the finest-cell average. The cube volume cancels when converting normalized expectations back to integrals. Taking a union over grids and rescaling $\Psi$ costs at most $3^d8^d(1+d\log8)$ times the constant above. Truncated level sets increase to the full dyadic level set. The original level set is open, even for an uncountable set of allowed lengths.

In (10), the witness regions are disjoint in their first coordinate. Each has measure $2^{N-2}|E|$. The auxiliary length $B$ may depend on $N$ and cancels from the inequality. For local divergence, the common dilation used in Section 8 is available for Soria’s four sides. The periodic copies preserve witnesses across a torus boundary. The total exceptional measure is summable, and Jensen with weights $2^{-k}$ followed by monotone convergence gives the stated integrability.

## Verification boundary

See [NOTES.md](NOTES.md) for the correspondence between the paper and the seven Lean files. The proof of the main theorem remains partly on paper. The audit concerns mathematical validity. It does not establish publication priority.
