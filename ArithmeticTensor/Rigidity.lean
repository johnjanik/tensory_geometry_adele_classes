module

public import ArithmeticTensor.FreeRigidity
public import ArithmeticTensor.Generators
public import ArithmeticTensor.Pairing

/-!
# A unital natural isomorphism preserves each free basis

Use the free-basis lemma with the augmentation of each equivariant free sheaf.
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

alias basis_of_aug := ArithmeticTensor.basis_of_aug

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
