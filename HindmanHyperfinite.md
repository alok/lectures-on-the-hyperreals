# Hindman’s finite sums and products in an ultrapower

A Lean 4 companion to Chapters 3 (the ultrapower), 12 (hyperfinite sets),
and 17 (Ramsey theory) of *Lectures on the Hyperreals*.

Given a finite coloring of the positive naturals, the finite
sums-and-products statement asks for a set of every positive finite size
whose nonempty subset sums and products all have one color. Singleton sets
are included; neither the empty sum/product nor the color of zero is tested.

The hyperfinite formulation replaces “every ordinary finite size” with one
internal witness of infinite size: its cardinality is `[i ↦ i]`, the
`omegaNat` of Chapter 3. Its nonempty **internal** subsets, even those
of nonstandard size, pass the color test. An internal finite-set germ is
an equivalence class of sequences of ordinary finite sets; the size and
subset tests are invariant under changing representatives on a small set.

| Lean declaration | What it proves |
| --- | --- |
| `finite_to_hyperfinite` | Choose witnesses coordinatewise for any eventually positive size germ; one standard color works on an ultrafilter-large set. No extra saturation axiom is needed. |
| `hyperWitness_iff_internal_subsets` | The lifted predicate is precisely positivity plus the color test for every nonempty internal subset. Choosing bad subsets coordinatewise would give one internal counterexample. |
| `hyperfinite_to_finite` | An internally unbounded-size witness gives each ordinary finite size. Pick a good coordinate and restrict there; no standard-part operation is used. |
| `finite_iff_hyperfinite` | The two formulations are equivalent in the canonical free ultrapower. |

`finiteProblem_uniform_color` extracts one standard color for all finite sizes.
The resulting finite witnesses are not required to be nested.

This does **not** give an infinite monochromatic set of ordinary integers.
That stronger statement fails even for distinct pairwise sums and products
([Hindman, Ivan and Leader, Theorem 3.1](https://nyjm.albany.edu/j/2023/29-13v.pdf)).
It also gives no color guarantee for mixed expressions such as `x + yz`.

## Sources and proof boundary

The [September preprint](https://github.com/openai/math/tree/main/preprints/Monochromatic-finite-sums-and-products-in-the-positive-integers-September-23-2026)
proves the hard standard finite theorem. [Yao Xu's Lean formalization](https://github.com/cadamcat/hindman-sums-products-lean4/tree/09b8fde6e5cd5c7217c93f212b5162092aaa848b)
checks the bare finite statement on Lean 4.34.1 with patched dependencies.
This companion proves an unconditional equivalence, not a new proof of the
hard standard direction or an import of Xu’s result into Lean 4.35.0.
It does not formalize the additional power-separation or algebraic-independence
claims. For related techniques see [Di Nasso, *Hypernatural numbers in arithmetic
Ramsey theory*](https://arxiv.org/abs/2607.25511).

Run `lake build LecturesOnTheHyperreals.HindmanHyperfinite` to check the module.
Chapter 17 names the specialization `finite_sums_products_iff_omegaNat`.
The source reports the kernel dependencies of the two main equivalences.

## Next formalization target: separated scales

The band lemma below is checked in `HindmanBands.lean` as
`pow_lt_of_same_band_residue`. The subsequent application to whole
configurations and algebraic independence remains a proof sketch. For
positive integers ≥ 2, let b_k = 2^(2^k) and assign each number in
[b_k, b_(k+1)) the auxiliary label k modulo L, with L ≥ 2. If x < y and
x, y, xy share this label, x and y cannot lie in the same interval:
the product of two numbers in that interval lies in the very next
interval. Consequently the two interval indices differ by at least L,
and y > x^(2^(L−1)).

Refine the original coloring by this label, isolate all integers up to a
chosen bound in individual colors, and optionally refine further by
residue modulo a fixed positive q. For size at least two, the finite theorem
then simultaneously gives arbitrarily large prescribed power gaps and
divisibility by q: the common residue r satisfies 2r = r modulo q because
a pair and its sum share their refined color. Size one can be chosen
directly. For fixed size m, the sum plus product of a prefix is bounded by
m M^(m−1), where M is its largest entry. A sufficiently large power gap,
together with a sufficiently large first entry, thus also yields the
stronger gap above any prescribed power of that sum plus product.

The next nonstandard step is to let the size, gap exponent, and initial
lower bound grow along the ultrapower. At each standard finite arity,
reverse lexicographic order on exponents then singles out a leading
monomial that dominates every competing monomial. Turning that argument
into a formal algebraic-independence theorem over the embedded standard
reals still needs a proof about polynomial evaluation in the hyperreal
field, separate from the coloring transfer proved here.
