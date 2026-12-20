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

## Proof checks

**Two shifted tables.** The gap in [SoriaEntropy.lean](SoriaEntropy.lean) is written with $y\log y$ on entries shifted by $c$. Subtracting $(t+c)\log c+t$ to get $\phi_c(t)$ changes the function by an affine term. It cancels in the four-term gap. The Lean theorems `Soria.swap_nonneg` and `Soria.swap_bound` prove both assertions of Lemma 4, with constant 864 for a parent mean at most one.

**Order of testing.** In [SoriaSweep.lean](SoriaSweep.lean), the values $F(S)$ are arbitrary real numbers at a point. A path consists of adjacent moves with increasing bit labels before the move. The initial word has distinct labels. The sum in the Lean statement runs over the actual past exchanges crossing the prefix. When labels are assigned in the order of the initial word, these are exactly the inversions in (8).

- `reconstruct` follows the change in each prefix sum.
- `reconstruct_stopped` permits truncation when the relevant parent means are bounded.
- `initial_prefix` treats a first crossing in the initial word, using only the shorter prefixes.
- `next_prefix` proves the later case from bounds on the tests already performed. The new value can have any size.

Both modules compiled with Lean 4.35.0-rc2 and the cached mathlib sources for the revision in [lakefile.toml](lakefile.toml). The checks used the local dependency cache. Both modules also passed `leanchecker --fresh`. The six printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.

The ordering construction, entropy potential over the full path, martingale estimates, passage to Euclidean grids, and sharpness arguments remain written proofs.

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

## Search record, 20 December 2026

The literature search included the preprint and published versions available online, the recent results above and searches for the four sides, monomial bases, two-parameter rectangular maximal operators, and weak endpoint bounds. A similarly titled [paper on Soria bases](https://bpb-us-w2.wpmucdn.com/sites.baylor.edu/dist/f/83/files/2022/02/DHSJGEA2022.pdf) studies the different three-dimensional family $(s,2^N/s,t)$.

GitHub checks included searches of indexed code, repository descriptions and READMEs, commits, and issues. Examples of the search terms are `"2609.23895"`, `"Soria" "Martikainen" "rectangles"`, `"Zygmund" "Soria" "monomial"`, `"Soria" "one logarithm"` and `"Soria" "maximal" "endpoint"`. File paths in the [MathNotSlop snapshot](https://github.com/alexlegeartis/MathNotSlop/tree/8f1cf23b2755caefd39057f6e96e5ac9d9cc7645) and [solved-conjectures snapshot](https://github.com/1337isnot1337/solved-conjectures/tree/0f68c661018a35056d4789f3af45be8bfa3464df) were also screened.

No earlier proof of the same weak endpoint was identified in the material checked. Search coverage is incomplete, particularly for recent uploads, unindexed PDFs and differently worded results. Some broad GitHub queries returned partial results. Priority remains open to correction.
