module

public import ArithmeticTensor.MonoidalSheaf
public import ArithmeticTensor.FiberGroupoid
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Strong symmetric monoidal fiber functors in Mathlib

Mathlib's monoidal instance on SemimoduleCat uses a common universe for
scalars and carriers. Here we take the space and group in Type, as for
ordinary number fields. The explicit comparison and reconstruction
theorems also apply to larger spaces.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct
noncomputable section

namespace ArithmeticTensor.ESheaf

variable {X G : Type} [TopologicalSpace X] [Group G] [MulAction G X]
  [ContinuousConstSMul G X] {R : Type} [CommSemiring R] {B : Scalars R G X}
  {x y : X}

omit [ContinuousConstSMul G X] in
theorem unitEquiv_symm_one (B : Scalars R G X) (x : X) :
    (unitEquiv B x).symm 1 = unitVec B x :=
  (unitEquiv B x).symm_apply_eq.mpr (unitEquiv_unitVec B x).symm

/-- Tensor and unit comparisons, with the associativity and unitality diagrams. -/
def omegaCore (B : Scalars R G X) (x : X) : (omega B x).CoreMonoidal where
  εIso := (unitEquiv B x).symm.toModuleIsoₛ
  μIso E F := (tensorComparison E F x).toModuleIsoₛ
  μIso_hom_natural_left {E F} f H := by
    apply SemimoduleCat.hom_ext
    apply tensor_fiber_ext (E := E) (F := H) (x := x)
    intro m n
    change merge F H x (fiberMap f x (E.germ x m) ⊗ₜ[R] H.germ x n) =
      fiberMap (tensorMap f (𝟙 H)) x (merge E H x (E.germ x m ⊗ₜ[R] H.germ x n))
    rw [fiberMap_germ, merge_germ, merge_germ, fiberMap_germ]
    rfl
  μIso_hom_natural_right {E F} H f := by
    apply SemimoduleCat.hom_ext
    apply tensor_fiber_ext (E := H) (F := E) (x := x)
    intro n m
    change merge H F x (H.germ x n ⊗ₜ[R] fiberMap f x (E.germ x m)) =
      fiberMap (tensorMap (𝟙 H) f) x (merge H E x (H.germ x n ⊗ₜ[R] E.germ x m))
    rw [fiberMap_germ, merge_germ, merge_germ, fiberMap_germ]
    rfl
  associativity E F H := by
    apply SemimoduleCat.hom_ext
    apply TensorProduct.ext
    apply tensor_fiber_ext (E := E) (F := F) (x := x)
    intro m n
    apply fiber_ext (E := H) (x := x)
    intro t
    change fiberMap (reassoc E F H).hom x
      (merge (tensor E F) H x (merge E F x (E.germ x m ⊗ₜ[R] F.germ x n) ⊗ₜ[R] H.germ x t)) =
      merge E (tensor F H) x (E.germ x m ⊗ₜ[R] merge F H x (F.germ x n ⊗ₜ[R] H.germ x t))
    rw [merge_germ, merge_germ, fiberMap_germ, merge_germ, merge_germ]
    rfl
  left_unitality E := by
    apply SemimoduleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext_ring
    apply fiber_ext (E := E) (x := x)
    intro m
    change (1 : R) • E.germ x m = fiberMap (leftUnit E).hom x
      (merge (unit B) E x ((unitEquiv B x).symm 1 ⊗ₜ[R] E.germ x m))
    rw [one_smul, unitEquiv_symm_one, unitVec, merge_germ, fiberMap_germ]
    exact congrArg (E.germ x) (one_smul (B.O x) m).symm
  right_unitality E := by
    apply SemimoduleCat.hom_ext
    apply TensorProduct.ext
    apply fiber_ext (E := E) (x := x)
    intro m
    apply LinearMap.ext_ring
    change (1 : R) • E.germ x m = fiberMap (rightUnit E).hom x
      (merge E (unit B) x (E.germ x m ⊗ₜ[R] (unitEquiv B x).symm 1))
    rw [one_smul, unitEquiv_symm_one, unitVec, merge_germ, fiberMap_germ]
    exact congrArg (E.germ x) (one_smul (B.O x) m).symm

instance (B : Scalars R G X) (x : X) : (omega B x).Monoidal :=
  (omegaCore B x).toMonoidal

instance (B : Scalars R G X) (x : X) : (omega B x).Braided where
  braided E F := by
    apply SemimoduleCat.hom_ext
    apply tensor_fiber_ext (E := E) (F := F) (x := x)
    intro m n
    change fiberMap (swap E F).hom x (merge E F x (E.germ x m ⊗ₜ[R] F.germ x n)) =
      merge F E x (F.germ x n ⊗ₜ[R] E.germ x m)
    rw [merge_germ, merge_germ, fiberMap_germ]
    rfl

/-- Bilinear compatibility is exactly Mathlib's monoidal naturality. -/
theorem isTensor_iff_isMonoidal (η : omega B x ≅ omega B y) :
    IsTensor η ↔ η.hom.IsMonoidal := by
  rw [isTensor_iff_square]
  constructor
  · rintro ⟨hu, ht⟩
    constructor
    · apply SemimoduleCat.hom_ext
      apply LinearMap.ext_ring
      change component η.hom (unit B) ((unitEquiv B x).symm 1) = (unitEquiv B y).symm 1
      rw [unitEquiv_symm_one, unitEquiv_symm_one]
      exact hu
    · intro E F
      exact SemimoduleCat.hom_ext (ht E F)
  · intro h
    constructor
    · have he := congrArg (fun f : SemimoduleCat.of R R ⟶ (unit B).fiber y => f.hom 1) h.unit
      change component η.hom (unit B) ((unitEquiv B x).symm 1) = (unitEquiv B y).symm 1 at he
      rw [unitEquiv_symm_one, unitEquiv_symm_one] at he
      exact he
    · intro E F
      have he := congrArg SemimoduleCat.Hom.hom (h.tensor E F)
      exact he

/-- The original reconstruction in the language of Mathlib monoidal functors. -/
def monoidalReconstruction [T0Space X] [Nontrivial R] [NoZeroDivisors R]
    (B : Scalars R G X) (idem : ∀ r : R, r + r = r) (x y : X) :
    {η : omega B x ≅ omega B y // η.hom.IsMonoidal} ≃ {g : G // g • x = y} :=
  (Equiv.subtypeEquivRight (fun η => (isTensor_iff_isMonoidal η).symm)).trans
    (reconstruction B idem x y).symm

end ArithmeticTensor.ESheaf
