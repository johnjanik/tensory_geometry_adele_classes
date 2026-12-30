module

public import ArithmeticTensor.Generators
public import ArithmeticTensor.Pairing

/-!
# A unital natural isomorphism preserves each free basis

For idempotent addition the order on a free semimodule detects its coordinate
axes. Pull a nonzero term of the image of a basis vector back by the inverse.
It must be supported on the original label. Naturality for the augmentation
then forces its unscaled preimage to have weight one.
-/

@[expose] public section

open Filter Topology CategoryTheory
open TopologicalSpace Finsupp ArithmeticTensor.ESheaf.Free
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}
variable {x y z : X}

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

abbrev atFiber (η : omega B x ≅ omega B y) (E : ESheaf B) :
    E.fiber x ≃ₗ[R] E.fiber y := (η.app E).toLinearEquivₛ

theorem Unital.symm {η : omega B x ≅ omega B y} (h : Unital η) : Unital η.symm := by
  change (atFiber η (unit B)).symm (unitVec B y) = unitVec B x
  exact (atFiber η (unit B)).symm_apply_eq.mpr (Eq.symm h)

variable [ContinuousConstSMul G X] [Nontrivial R] [NoZeroDivisors R]

/-- The component on every P_U, including U = X, maps basis vectors to basis vectors. -/
theorem Unital.basis {η : omega B x ≅ omega B y} (h : Unital η)
    (idem : ∀ a : R, a + a = a) {U : Opens X} (i : Label G U x) :
    ∃ j : Label G U y, component η.hom (P B U) (Free.basis B i) = Free.basis B j := by
  let L := fiberEquiv B U x
  let D := fiberEquiv B U y
  let e := (L.symm.trans (atFiber η (P B U))).trans D
  let ε := (unitEquiv B x).toLinearMap.comp
    ((fiberMap (aug B U) x).comp L.symm.toLinearMap)
  have hl (l : Label G U x) : L.symm (single l 1) = Free.basis B l :=
    L.symm_apply_eq.mpr (fiberEquiv_basis l).symm
  have hd (j : Label G U y) : D.symm (single j 1) = Free.basis B j :=
    D.symm_apply_eq.mpr (fiberEquiv_basis j).symm
  have hε (l) : ε (single l 1) = 1 := by
    change unitEquiv B x (fiberMap (aug B U) x (L.symm (single l 1))) = 1
    rw [hl, aug_basis]
    exact unitEquiv_unitVec B x
  have hμ (j) : ε (e.symm (single j 1)) = 1 := by
    change unitEquiv B x (fiberMap (aug B U) x (L.symm
      (L (component η.inv (P B U) (D.symm (single j 1)))))) = 1
    rw [L.symm_apply_apply, hd, ← natural, aug_basis]
    have hu : component η.inv (unit B) (unitVec B y) = unitVec B x := h.symm
    exact (congrArg (unitEquiv B x) hu).trans (unitEquiv_unitVec B x)
  obtain ⟨j, hj⟩ := basis_of_aug idem e ε hε hμ i
  refine ⟨j, D.injective ?_⟩
  change D (component η.hom (P B U) (L.symm (single i 1))) = single j 1 at hj
  rw [hl] at hj
  exact hj.trans (fiberEquiv_basis j).symm

end ArithmeticTensor.ESheaf
