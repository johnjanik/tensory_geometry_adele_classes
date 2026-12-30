module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Rigidity of the free basis over an additively idempotent semiring

The order on a free semimodule detects its coordinate axes. Pull a
nonzero term of the image of a basis vector back by the inverse. It
must be supported on the original label. The augmentation then forces
its unscaled preimage to have weight one.
-/

@[expose] public section

open Finsupp
namespace ArithmeticTensor

/-- A coordinate of the image suffices to identify a basis vector.
Only the augmentation of the inverse images is needed. -/
theorem basis_of_aug {R : Type*} [CommSemiring R] [Nontrivial R] [NoZeroDivisors R] {I J : Type*}
    (idem : ∀ a : R, a + a = a) (e : (I →₀ R) ≃ₗ[R] (J →₀ R))
    (ε : (I →₀ R) →ₗ[R] R) (hε : ∀ i, ε (single i 1) = 1)
    (hμ : ∀ j, ε (e.symm (single j 1)) = 1) (i : I) :
    ∃ j, e (single i 1) = single j 1 := by
  let w := e (single i 1)
  have hw : w ≠ 0 := e.map_ne_zero_iff.mpr (single_ne_zero.mpr one_ne_zero)
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hw
  have hterm : w j • single j 1 + w = w := by
    rw [Finsupp.smul_single_one]
    ext k
    by_cases h : k = j
    · subst k
      rw [_root_.add_apply, single_eq_same, idem]
    · rw [_root_.add_apply, single_eq_of_ne h, zero_add]
  have h := congrArg e.symm hterm
  have hi : e.symm w = single i 1 := e.symm_apply_apply _
  rw [map_add, map_smul, hi] at h
  let v := e.symm (single j 1)
  have hv : v = single i (v i) := by
    ext l
    by_cases he : l = i
    · subst l
      rw [single_eq_same]
    rw [single_eq_of_ne he]
    have hc := DFunLike.congr_fun h l
    rw [_root_.add_apply, single_eq_of_ne he, add_zero, _root_.smul_apply, smul_eq_mul] at hc
    exact (mul_eq_zero.mp hc).resolve_left hj
  have hone : v i = 1 := by
    calc
      v i = ε (single i (v i)) := by
        rw [← Finsupp.smul_single_one, map_smul, hε, smul_eq_mul, mul_one]
      _ = ε v := congrArg ε hv.symm
      _ = 1 := hμ j
  rw [hone] at hv
  exact ⟨j, e.eq_symm_apply.mp hv.symm⟩

end ArithmeticTensor
