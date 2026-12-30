module

public import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# Recovering the labels of a free semimodule

Pages 3 and 5 of *Tensor geometry of adèle classes*. Mathlib's coalgebra on
`ι →₀ R` has the diagonal comultiplication and the augmentation as counit.
The argument uses neither subtraction nor a finite enumeration of the labels.
-/

@[expose] public section

open Coalgebra
open scoped TensorProduct

noncomputable section

namespace ArithmeticTensor

variable {ι : Type*} {R : Type*} [CommSemiring R]

/-- Evaluate a tensor at the ordered pair of coordinates `(i, j)`. -/
def tensorCoeff (R : Type*) [CommSemiring R] (i j : ι) :
    ((ι →₀ R) ⊗[R] (ι →₀ R)) →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap.comp
    (TensorProduct.map (FunLike.evalLinearMap R (ι →₀ R) i)
      (FunLike.evalLinearMap R (ι →₀ R) j))

@[simp]
theorem tensorCoeff_tmul (i j : ι) (v w : ι →₀ R) :
    tensorCoeff R i j (v ⊗ₜ[R] w) = v i * w j := by
  simp [tensorCoeff]

/-- A diagonal tensor has zero coefficients away from the diagonal. -/
theorem tensorCoeff_comul_of_ne {i j : ι} (hij : i ≠ j) (v : ι →₀ R) :
    tensorCoeff R i j (comul v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw, zero_add]
  | single k r =>
    by_cases h : i = k
    · subst k
      simp [Finsupp.single_eq_of_ne hij.symm]
    · simp [Finsupp.single_eq_of_ne h]

/-- Only the comultiplication equation is needed to rule out a mixed term. -/
theorem mul_coeff_eq_zero_of_comul {v : ι →₀ R} (hv : comul v = v ⊗ₜ[R] v)
    {i j : ι} (hij : i ≠ j) : v i * v j = 0 := by
  simpa only [hv, tensorCoeff_tmul] using tensorCoeff_comul_of_ne hij v

/-- Each basis vector is group-like, including over semirings with zero divisors. -/
theorem isGroupLikeElem_single (R : Type*) [CommSemiring R] (i : ι) :
    IsGroupLikeElem R (Finsupp.single i (1 : R)) := by
  constructor <;> simp

variable [Nontrivial R] [NoZeroDivisors R]

/-- Normalized group-like elements have exactly one coordinate, of weight one. -/
theorem isGroupLikeElem_iff_existsUnique (v : ι →₀ R) :
    IsGroupLikeElem R v ↔ ∃! i : ι, v = Finsupp.single i (1 : R) := by
  constructor
  · intro hv
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hv.ne_zero
    have hs : v = Finsupp.single i (v i) := by
      ext j
      by_cases h : j = i
      · subst j
        simp
      · rw [Finsupp.single_eq_of_ne h]
        exact (mul_eq_zero.mp (mul_coeff_eq_zero_of_comul hv.comul_eq_tmul_self h)).resolve_right hi
    have hε := hv.counit_eq_one
    rw [hs, Finsupp.counit_single, CommSemiring.counit_apply] at hε
    rw [hε] at hs
    refine ⟨i, hs, fun j hj => ?_⟩
    exact Finsupp.single_left_injective one_ne_zero (hj.symm.trans hs)
  · rintro ⟨i, rfl, _⟩
    exact isGroupLikeElem_single R i

/-- Recover the original label type from the coalgebra, for any cardinality. -/
def basisEquivGroupLike (R ι : Type*) [CommSemiring R] [Nontrivial R] [NoZeroDivisors R] :
    ι ≃ GroupLike R (ι →₀ R) :=
  Equiv.ofBijective (fun i => ⟨Finsupp.single i 1, isGroupLikeElem_single R i⟩) (by
    constructor
    · intro i j h
      exact Finsupp.single_left_injective one_ne_zero (congrArg GroupLike.val h)
    · rintro ⟨v, hv⟩
      obtain ⟨i, hi, _⟩ := (isGroupLikeElem_iff_existsUnique v).mp hv
      exact ⟨i, GroupLike.val_injective hi.symm⟩)

@[simp]
theorem basisEquivGroupLike_val (i : ι) :
    (basisEquivGroupLike R ι i).val = Finsupp.single i 1 := rfl

end ArithmeticTensor
