# A sharp $L\log L$ bound for Soria’s rectangles

**Letian Cheng** · Revised draft · 20 December 2026

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [Proof audit](AUDIT.md) · [Sources and verification](NOTES.md)

Soria singled out four-dimensional rectangles with side lengths

$$
s,\qquad t,\qquad (st)^{1/2},\qquad (st^2)^{1/3},\qquad s,t>0.
$$

How much integrability guarantees that local rectangle averages converge almost everywhere? The draft proves that one logarithm suffices and is optimal. For the maximal estimate, [Martikainen, Theorem E(1) and p. 8](https://arxiv.org/pdf/2609.23895v3#page=7) obtained the power $3/2$ and explicitly left the exponent $1$ open.

## The criterion

Give the coordinates of a family of axis-parallel rectangles a fixed order. For any two side-length vectors, read their coordinatewise differences in that order and discard zeros. Suppose the signs change at most once. For the uncentered maximal operator over all translates, the paper proves

$$
|\{x : M f(x)>\lambda\}| \le C_d\int_{\mathbb R^d}
  \frac{|f(x)|}{\lambda}\log\left(e+\frac{|f(x)|}{\lambda}\right)\,dx.
$$

Only the dimension enters the constant. For Soria’s family, put the two geometric means between $s$ and $t$. The logarithms then sample an affine function at $0,1/2,2/3,1$.

The criterion also covers successive nondecreasing dependence and all two-parameter monomials with nonnegative exponents, in any finite dimension. Section 7 proves sharpness when two sides can be prescribed freely. Section 8 constructs divergence examples for Soria’s family in every smaller Young class with growth $o(t\log t)$.

## Proof and checks

The proof orders the dyadic refinements, exchanges each pair at most once, and pays for the mixed differences using two shifted entropies. Stopping at the first large average makes the truncated expansion exact.

| File | Scope |
| --- | --- |
| [SoriaEntropy.lean](SoriaEntropy.lean) | Real-variable entropy inequality for a single exchange, Lemma 4 |
| [SoriaSweep.lean](SoriaSweep.lean) | Pointwise reconstruction and the order of the first-crossing tests, Section 5 |
| [SoriaEnergy.lean](SoriaEnergy.lean) | Weighted potential and exclusion of future exchanges |
| [SoriaMaximal.lean](SoriaMaximal.lean) | Discrete maximal inequality, orthogonality and the two-coordinate estimate |
| [SoriaCube.lean](SoriaCube.lean) | Conditional means on actual finite cubes and estimates for clipped arrays |
| [SoriaLocal.lean](SoriaLocal.lean) | Conditional entropy bounds summed over the full cube |
| [SoriaPathBounds.lean](SoriaPathBounds.lean) | Initial and mixed energy estimates along a refinement path |
| [audit.py](audit.py) | Counterexamples to three invalid variants and exact checks of the dyadic grids |
| [verify.py](verify.py) | Exact finite tests of the ordering, reconstruction, cancellation, orthogonality and projection formulas |

The main theorem is a written proof for Lebesgue measure. Seven Lean modules verify the main local, path and maximal estimates. The full maximal inequality and differentiation theorem have not been formalized. The draft has not undergone peer review.

## Reproduction

With Lean and Lake installed, the pinned toolchain and mathlib revision are specified in [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml).

```sh
lake update
lake exe cache get
lake build
lake env leanchecker --fresh SoriaPathBounds
python3 verify.py
python3 audit.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The finite tests need Python 3.10 or later and use only the standard library. The PDF uses pdfLaTeX with TeX Gyre Termes.
