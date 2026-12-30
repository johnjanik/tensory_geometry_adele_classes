module

public import ArithmeticTensor.GroupLike
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Basic.Real.Basic

/-!
# The max-plus coefficients of the manuscript

Mathlib 4.37.1 supplies max-plus operations, but bundles the commutative
semiring only on the min-plus side. The instances here are scoped to
`ArithmeticTensor`. Outside this namespace use `open scoped ArithmeticTensor`.
-/

@[expose] public section

open Coalgebra MaxTropical
open scoped TensorProduct

namespace ArithmeticTensor

/-- The max-plus extension of an ordered additive monoid by minus infinity. -/
abbrev MaxPlus (Γ : Type*) := MaxTropical (WithBot Γ)

variable {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

scoped instance maxPlusCommSemiring : CommSemiring (MaxPlus Γ) where
  zero_mul _ := untrop_injective (by simp)
  mul_zero _ := untrop_injective (by simp)

scoped instance maxPlusNoZeroDivisors : NoZeroDivisors (MaxPlus Γ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    simpa only [← untrop_inj_iff, untrop_zero, untrop_mul, WithBot.add_eq_bot] using h

/-- The manuscript's tropical scalars, in the max-plus convention. -/
abbrev TropicalReal := MaxPlus ℝ

/-- In a tropical free semimodule, a group-like vector has exactly one finite
coordinate, and that coordinate is the real number zero. -/
theorem tropical_groupLike_iff {ι : Type*} (v : ι →₀ TropicalReal) :
    IsGroupLikeElem TropicalReal v ↔ ∃! i : ι, v = Finsupp.single i (trop (0 : WithBot ℝ)) :=
  isGroupLikeElem_iff_existsUnique v

/-- The two equations on page 3, stated directly for the real max-plus scalars. -/
theorem tropical_diagonal_counit_iff {ι : Type*} (v : ι →₀ TropicalReal) :
    comul v = v ⊗ₜ[TropicalReal] v ∧ counit (R := TropicalReal) v = 1 ↔
      ∃! i : ι, v = Finsupp.single i (1 : TropicalReal) := by
  rw [← isGroupLikeElem_iff_existsUnique, isGroupLikeElem_iff, and_comm]

end ArithmeticTensor
