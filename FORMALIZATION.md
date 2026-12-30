# Lean work plan for Tensor geometry of adèle classes

The [manuscript](adele-class-tensor-geometry.pdf) uses two different sizes of
representation category. Pages 3 and 5 use free objects on arbitrary sets.
Pages 6 and 7 restrict to finite free objects. The formalization must keep
these hypotheses separate.

## What Lean checks

The first milestone is complete. The library also checks the number field
case of the action and the open-set test on page 3. Import
`ArithmeticTensor` for the whole library or `ArithmeticTensor.Tropical` for
the group-like theorem alone. Use `open scoped ArithmeticTensor` to enable
the max-plus instances without changing Mathlib globally.

| Module | Main declarations in `ArithmeticTensor` | Result |
| --- | --- | --- |
| [GroupLike](ArithmeticTensor/GroupLike.lean) | `isGroupLikeElem_iff_existsUnique`, `basisEquivGroupLike` | The normalized group-like elements are exactly the basis vectors. |
| [Tropical](ArithmeticTensor/Tropical.lean) | `tropical_groupLike_iff`, `tropical_diagonal_counit_iff` | The unique finite coefficient is the real number zero. |
| [Labels](ArithmeticTensor/Labels.lean) | `relabelEquiv`, `labelEquiv_basis` | Coalgebra maps correspond to functions, and isomorphisms induce bijections. |
| [Regular](ArithmeticTensor/Regular.lean) | `commutesWithRight_iff` | A coalgebra map commuting with right translations is a unique left translation. |
| [Transport](ArithmeticTensor/Transport.lean) | `translatedFiberEquiv`, `regularTransportEquiv`, `regularTransportEquiv_comp` | For a group acting on a T₀ space, preservation of the prescribed open subspaces recovers the target. Composition agrees with multiplication. |
| [Adele](ArithmeticTensor/Adele.lean) | `adeleTransportEquiv`, `adele_stabilizer_zero`, `adele_stabilizer_of_ne_zero` | The action of field units on the full adèle ring of a number field has full stabilizer at zero and trivial stabilizer elsewhere. |
| [Idele](ArithmeticTensor/Idele.lean) | `ideleEquivalence`, `principalIdeleIso`, `ideleClassAction_injective`, `ideleFunctor_iso_iff` | Two idèles give naturally isomorphic symmetries of the action groupoid exactly when they give the same idèle class. |

The transport proof **starts from the stated fiber description** of the
objects $P_U$. It checks the first two steps of page 3 at the level of
fibers. To finish reconstruction, construct those sheaves, identify their
evaluated fibers, derive the subspace conditions from naturality, and prove
that the regular component determines the action on every germ. The
function field case and the calculations for the two rational sites remain
open in this project.

## First milestone — recover a set from its free coalgebra

For an arbitrary type `ι` and a nontrivial commutative semiring `R` without
zero divisors, take the free semimodule `ι →₀ R` of finitely supported
functions. Write `e i = Finsupp.single i 1`. Use Mathlib's existing coalgebra
with `Δ (e i) = e i ⊗ e i` and `ε (e i) = 1`. Prove the following statements.

1. For distinct indices `i` and `j`, the coordinate functional extracting
   `(i,j)` on the tensor square vanishes on `Δ v`.
2. For a group-like `v` this gives `v i * v j = 0`. The counit rules out the
   zero vector. Choose a nonzero coordinate, deduce that all others vanish,
   then use the counit again to identify its value as one.
3. Prove the converse and uniqueness. Bundle the result as an equivalence
   `ι ≃ GroupLike R (ι →₀ R)`. No finiteness, decidable equality, additive
   inverses, or group structure on the index type should appear as assumptions.
4. Instantiate the theorem for the real max-plus semiring. The additive zero
   is minus infinity and the multiplicative unit is the finite real zero.
   Check both operations explicitly to guard against reversing the order.
5. Use preservation of group-like elements to recover the bijection of basis
   labels induced by a coalgebra isomorphism. For the regular group action,
   show that commuting with right translations forces a left translation.

This is the algebraic step in the proof on page 3. Recovering the target of a
multiplication arrow also uses the subspaces indexed by open sets.

## Toolchain and dependencies

Pin Lean and Lake to `leanprover/lean4:v4.37.1` and
[Mathlib v4.37.1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf)
at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Mathlib is the sole direct
Lake dependency. Track `lean-toolchain`, `lakefile.toml` and the resolved
`lake-manifest.json`. Keep downloads and build products under ignored `.lake/`.
The module names below are relative to `Mathlib` and include transitive imports.

| First milestone | Mathlib modules | What to reuse |
| --- | --- | --- |
| Free coalgebra | `RingTheory.Coalgebra.Basic`, `RingTheory.Coalgebra.GroupLike` | `Finsupp.instCoalgebra`, `comul_single`, `counit_single`, `IsGroupLikeElem`, `GroupLike` |
| Tensor coordinates | `LinearAlgebra.TensorProduct.Map`, `LinearAlgebra.TensorProduct.Associator` | Tensor products of coordinate projections and the scalar unitor |
| Tropical scalars | `Algebra.Tropical.Basic`, `Basic.Real.Basic` | `MaxTropical`, `WithBot`, real ordered addition. Supply missing max-plus instances locally. |
| Transport | `RingTheory.Coalgebra.Equiv`, `RingTheory.Coalgebra.Hom` | Coalgebra equivalences and preservation of group-like elements |
| Open subspaces | `LinearAlgebra.Finsupp.Supported`, `Topology.Separation.Basic` | Supported submodules, their free bases and the T₀ separation criterion |
| Idèle symmetries | `NumberTheory.NumberField.AdeleRing`, `CategoryTheory.Monoidal.End`, `CategoryTheory.Monoidal.Skeleton`, `GroupTheory.QuotientGroup.Defs` | Principal subgroup, composition of endofunctors, isomorphism classes and quotient maps |

### Relationship to constantterm/gln

The [idèle definitions in `GaussianFoundations.Ideles`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L13769-L13829)
use Mathlib's `IdeleGroup.unitEmbedding` for the diagonal and
`IdeleClassGroup (𝓞 K) K` for the quotient. We use those same types and
the same `QuotientGroup.lift` construction. Here the homomorphism sends an
idèle to the natural isomorphism class of its multiplication functor.
Evaluating a natural isomorphism to the identity at the adèle $1$ proves
that the kernel is exactly the principal subgroup. This gives a faithful
action up to natural isomorphism, retaining the object $0$ and its stabilizer.

The inspected revision of `gln` uses
[Lean 4.34.1](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/lean-toolchain)
and [Mathlib `d13f23b`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/lakefile.toml#L5-L8).
It serves as a reference. All proofs here compile against the single Mathlib
pin above without importing any challenge statements or adding a second
toolchain.

## Subsequent milestones and prerequisites

| Step | Depends on | Mathlib entry points | Result to check |
| --- | --- | --- | --- |
| 2. Adèle action (pp. 2–3, 8) | 1 for the regular action | `NumberTheory.NumberField.AdeleRing`, `CategoryTheory.Action`, `GroupTheory.GroupAction.Basic` | Construct the action of the units of a number field on its full adèle ring. Prove the isotropy formulas at zero and away from zero. Keep the idèle class quotient separate. |
| 3. Semimodule sheaves (pp. 2–5) | 1 | `Algebra.Category.ModuleCat.Monoidal.Symmetric`, `CategoryTheory.Sites.Point.Basic`, `CategoryTheory.Sites.Point.Monoidal` | Define sheaves of semimodules over varying semiring sheaves and scalar-extended fibers. Prove the free-object and tensor comparison isomorphisms. The bundled `SheafOfModules` uses rings. |
| 4. Reconstruction (pp. 3, 5) | 1–3 | `CategoryTheory.Sites.Point.Category`, `CategoryTheory.Monoidal.Functor` | Recover maps on labels naturally in the sheaf of sets. Use the free sheaves on translates of open sets to prove the arrow criterion and composition law. |
| 5. Rational sites (pp. 4–5) | 3–4 | `CategoryTheory.SingleObj`, `CategoryTheory.Sites.Point.Basic`, `Algebra.Tropical.Basic` | Define the Frobenius action, dilation site and sheaf of integral-slope convex functions. Prove point and stabilizer descriptions, keeping the finite idèlic unit quotient explicit. |
| 6. Finite free models (pp. 6–7) | 1 and the site definitions in 5 | `CategoryTheory.Action.Monoidal`, `RepresentationTheory.Basic`, `Topology.Algebra.Category.ProfiniteGrp.Completion` | Classify invertible tropical matrices, normalize cocycles, identify intertwiners, then compute the two tensor automorphism groups. |

The finite-group reconstruction in `RepresentationTheory.Tannaka` assumes an
integral domain. Treat it as a comparison result. The tropical argument must
work with idempotent addition.

## Verification

From the repository root with Elan installed, fetch the compiled imports,
build the library, then run the regression tests.

```sh
lake exe cache get Mathlib.RingTheory.Coalgebra.GroupLike Mathlib.Algebra.Tropical.Basic \
    Mathlib.Basic.Real.Basic Mathlib.LinearAlgebra.Finsupp.Supported \
    Mathlib.CategoryTheory.Action Mathlib.Topology.Separation.Basic \
    Mathlib.GroupTheory.GroupAction.Basic Mathlib.NumberTheory.NumberField.AdeleRing \
    Mathlib.CategoryTheory.Monoidal.End Mathlib.CategoryTheory.Monoidal.Skeleton
lake build
lake test
```

[ArithmeticTensorTest.lean](ArithmeticTensorTest.lean) checks both tropical
operations and identities, empty and infinite index types, a wrong weight,
two distinct labels, and the order of the regular action. It prints the
axioms of the central results and rejects any axiom outside `propext`,
`Classical.choice` and `Quot.sound` for the listed declarations.
