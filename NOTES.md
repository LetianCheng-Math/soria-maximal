# Sources, scope and checks

## Which question is answered?

The [1986 paper by Fernando Soria](https://annals.math.princeton.edu/1986/123-1/p01) concerns Zygmund’s differentiation problem. The attribution of the specific monomial example to page 7 follows [Henri Martikainen, version 3, pp. 7–8](https://arxiv.org/pdf/2609.23895v3#page=7). The original bibliographic record was checked. The account of Soria’s suggestion is taken from Martikainen.

On 4 December 2026, Martikainen recorded a weak estimate with logarithmic exponent $3/2$ for the four sides in Theorem E(1). Page 8 singles out the two families
$(s,t,(st)^{1/2},(st^2)^{1/3})$ and $(s,t,st,st^2)$ and asks for exponent $1$. The [associated formalization](https://github.com/hjmartik/ZygmundConjecture/blob/cb1cf26534e8203c1bca873de452a6da29081000/MAIN-STATEMENTS.md#dependent-side-estimates) also states $3/2$ in part 1. The sharp strong $L^p$ growth was already known from this work. A sharp strong estimate alone need not give the proposed weak endpoint.

Theorem 1 of this draft yields the weak estimate with exponent $1$ for both examples and for the Lebesgue case of Theorem E(1). Section 7 gives a direct lower bound. The proof is independent of the upper bounds in Martikainen’s work.

The assumptions matter.

- The measure is Lebesgue measure. Martikainen also treats rectangular weights.
- Soria’s counterexample for arbitrary coordinatewise nondecreasing dependence does not impose the successive dependence used here. [Giorgi Oniani, Theorem 3.2](https://www.impan.pl/shop/publication/transaction/download/product/116631#page=4), published online 14 December 2026, gives counterexamples for differentiation even with prescribed free sides. These results leave room for the ordered families of this paper.
- The monomial argument uses an open half-plane for the nonzero exponent vectors. No conclusion is drawn for arbitrary signed exponents outside this hypothesis.
- The sharpness statement for families with two free sides concerns the global maximal inequality. Section 8 uses common dilation invariance for the local divergence construction in Soria’s example.

## What Lean verifies

The current audit adds five modules to the two in the first draft. The following references use the namespace of each Lean file. All finite averages are over independent fair bits.

| Module | Principal declarations | Connection to the paper |
| --- | --- | --- |
| [SoriaEntropy](SoriaEntropy.lean) | `swap_nonneg`, `swap_bound` | Lemma 4 for all nonnegative real tables, including the constant 864 |
| [SoriaSweep](SoriaSweep.lean) | `reconstruct`, `reconstruct_stopped`, `initial_prefix`, `next_prefix` | Equations (8)–(9) for actual paths. Earlier tests suffice in the initial word and after any exchange |
| [SoriaEnergy](SoriaEnergy.lean) | `initial_energy`, `path_energy`, `full_history` | Telescoping from local bounds. At a tested prefix, adjoining the future exchanges changes the contribution by zero |
| [SoriaMaximal](SoriaMaximal.lean) | `peak_bound`, `single`, `block` | Discrete proof of the one-coordinate maximal inequality and the two-index estimate for self-adjoint positive projections on a finite space |
| [SoriaCube](SoriaCube.lean) | `first_bound`, `mixed_bound` | Constructs the conditional projections explicitly and applies the estimates to clipped differences, including absent entries. The squared constants are 4 and 36 |
| [SoriaLocal](SoriaLocal.lean) | `first_energy`, `exchange_energy` | Lifts the binary and four-entry inequalities to sums over the finite bit cube |
| [SoriaPathBounds](SoriaPathBounds.lean) | `initial`, `exchanges` | Equations (7) and (6) for the cube with counting measure, retaining the initial entropy difference |

The entropy in the code is $\theta(t)=(t+1)\log(t+1)+(t+2)\log(t+2)$. The difference $\theta-\Phi=(t+2)\log 2+2t$ is affine. Every conditional mean has the same integral, so this change cancels in every first and mixed entropy gap. Dividing a counting-measure inequality by the number of points gives the probability version.

In `Soria.PathBounds.exchanges`, the labels in the initial list must name distinct cube coordinates. Weights are in $[0,D]$ and decrease by at least one from the first bit to the second at every exchange. In the paper take $D=d-1$ and give each bit of string $i$ weight $d-i$. The final word contains all bits and the initial entropy is nonnegative in the paper’s normalization.

For `Soria.Cube.mixed_bound`, use the set of all bits outside a string together with its first $r$ bits at level $r$. These sets increase with $r$. An exchange at positions $p,q$ has a parent using no bits later than $p-1,q-1$ in the two corresponding strings. This verifies the visibility conditions called `Revealed`. Other strings are unrestricted. Use zeros for absent exchanges and at depth zero.

**Scope.** The ordering construction in Lemma 3, the uniform instantiation of the different finite statements for that path, the final combination of all groups and the level-set bound in Proposition 2, the Euclidean transfer, and Sections 7–8 remain written proofs. There is no single Lean theorem asserting (1) or (2).

**Checks run.** All seven modules were compiled from source with Lean 4.35.0-rc2 and the cached mathlib revision in [lakefile.toml](lakefile.toml). The local rebuild used a path manifest for the cached dependencies. The modules passed `leanchecker --fresh`. All 18 printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. For the detailed mathematical checks and independent calculations see [AUDIT.md](AUDIT.md).

## Exact finite tests

Run `python3 verify.py` without optimization. The script enumerates all admissible families, including the empty one, in two small products of depth ranges. It checks every two-bit table with entries between 0 and 4 and eight reproducible examples on longer strings. All conditional averages are computed with integer arithmetic.

| Quantity | Result |
| --- | ---: |
| Admissible families for string lengths (1,1,1,1) | 8,448 |
| Admissible families for string lengths (2,1,2) | 53,248 |
| Cubes tested | 633 |
| Prefix evaluations | 853,776 |
| First crossings in the initial word | 12,776 |
| First crossings after an exchange | 5,709 |
| Orthogonality checks | 532 |
| Projection identities | 3,100 |

The full identity held everywhere. The stopped identity held up to and including each first crossing. As a negative control the same comparison was continued afterwards, where the two expressions differed 511,802 times. This explains the restriction in (9). These finite tests illustrate the proof and cannot certify the estimates for all dimensions and depths.

The separate [audit script](audit.py) checks a two-bit first crossing and three false variants. It also checks grid nesting at positive and negative scales, 15,054 interval placements and 555,660 admissible pairs of shapes up to reversal. It shares no implementation with the original tests.

## Search record, 20 December 2026

The literature search included the preprint and published versions available online, the recent results above and searches for the four sides, monomial bases, two-parameter rectangular maximal operators, and weak endpoint bounds. A similarly titled [paper on Soria bases](https://bpb-us-w2.wpmucdn.com/sites.baylor.edu/dist/f/83/files/2022/02/DHSJGEA2022.pdf) studies the different three-dimensional family $(s,2^N/s,t)$.

GitHub checks included searches of indexed code, repository descriptions and READMEs, commits, and issues. Examples of the search terms are `"2609.23895"`, `"Soria" "Martikainen" "rectangles"`, `"Zygmund" "Soria" "monomial"`, `"Soria" "one logarithm"` and `"Soria" "maximal" "endpoint"`. File paths in the [MathNotSlop snapshot](https://github.com/alexlegeartis/MathNotSlop/tree/8f1cf23b2755caefd39057f6e96e5ac9d9cc7645) and [solved-conjectures snapshot](https://github.com/1337isnot1337/solved-conjectures/tree/0f68c661018a35056d4789f3af45be8bfa3464df) were also screened.

No earlier proof of the same weak endpoint was identified in the material checked. Search coverage is incomplete, particularly for recent uploads, unindexed PDFs and differently worded results. Some broad GitHub queries returned partial results. Priority remains open to correction.
