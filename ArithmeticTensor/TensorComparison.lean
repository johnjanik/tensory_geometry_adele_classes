module

public import ArithmeticTensor.SheafTensor

/-!
# Tensor comparison for evaluated fibers

The evaluation of the tensor sheaf is canonically the tensor product
of the evaluated fibers. The unit and the ordinary tensor square characterize
exactly the same natural isomorphisms as compatibility with all pairings.
-/

@[expose] public section

open Filter Topology CategoryTheory
open scoped TensorProduct
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}
variable {E F H : ESheaf B} {x y z : X}

variable [ContinuousConstSMul G X]

/-- The forward tensor comparison, on arbitrary sheaves. -/
def merge (E F : ESheaf B) (x : X) :
    E.fiber x ⊗[R] F.fiber x →ₗ[R] (tensor E F).fiber x :=
  TensorProduct.lift ((purePair E F).eval x)

/-- The backward comparison is induced by the two germ maps. -/
def separate (E F : ESheaf B) (x : X) :
    (tensor E F).fiber x →ₗ[R] E.fiber x ⊗[R] F.fiber x :=
  desc (E := tensor E F) (x := x) (TensorProduct.map (E.germ x) (F.germ x))

theorem merge_germ (m : E.M x) (n : F.M x) :
    merge E F x (E.germ x m ⊗ₜ[R] F.germ x n) =
      (tensor E F).germ x (m ⊗ₜ[B.O x] n) :=
  (purePair E F).eval_germ m n

theorem separate_germ (m : E.M x) (n : F.M x) :
    separate E F x ((tensor E F).germ x (m ⊗ₜ[B.O x] n)) =
      E.germ x m ⊗ₜ[R] F.germ x n := by
  rw [separate, desc_germ, TensorProduct.map_tmul]

omit [ContinuousConstSMul G X] in
theorem tensor_fiber_ext {V : Type*} [AddCommMonoid V] [Module R V]
    {f h : E.fiber x ⊗[R] F.fiber x →ₗ[R] V}
    (he : ∀ m n, f (E.germ x m ⊗ₜ[R] F.germ x n) = h (E.germ x m ⊗ₜ[R] F.germ x n)) :
    f = h := by
  apply TensorProduct.ext
  apply fiber_ext
  intro m
  apply fiber_ext
  intro n
  exact he m n

/-- Scalar extension commutes with the tensor product on all sheaves. -/
def tensorComparison (E F : ESheaf B) (x : X) :
    E.fiber x ⊗[R] F.fiber x ≃ₗ[R] (tensor E F).fiber x := by
  apply LinearEquiv.ofLinearMap (merge E F x) (separate E F x)
  · apply fiber_ext
    intro t
    change Tensor.T E F x at t
    induction t using TensorProduct.inductionOn with
    | tmul m n => rw [LinearMap.comp_apply, separate_germ, merge_germ, LinearMap.id_apply]
    | add _ _ ih it => rw [map_add, map_add, map_add, ih, it]
  · apply tensor_fiber_ext
    intro m n
    rw [LinearMap.comp_apply, merge_germ, separate_germ, LinearMap.id_apply]

theorem tensorComparison_pure (v : E.fiber x) (w : F.fiber x) :
    tensorComparison E F x (v ⊗ₜ[R] w) = (purePair E F).eval x v w := rfl

theorem Pairing.factor (β : Pairing E F H) (v : E.fiber x) (w : F.fiber x) :
    fiberMap β.lift x ((purePair E F).eval x v w) = β.eval x v w := by
  have h : (fiberMap β.lift x).comp (merge E F x) = TensorProduct.lift (β.eval x) := by
    apply tensor_fiber_ext
    intro m n
    rw [LinearMap.comp_apply, merge_germ, fiberMap_germ, β.lift_pure,
      TensorProduct.lift.tmul, β.eval_germ]
  exact LinearMap.congr_fun h (v ⊗ₜ[R] w)

/-- The usual commuting square with the tensor comparison isomorphisms. -/
def TensorSquare (η : omega B x ≅ omega B y) : Prop :=
  ∀ E F : ESheaf B, (component η.hom (tensor E F)).comp (tensorComparison E F x).toLinearMap =
    (tensorComparison E F y).toLinearMap.comp (TensorProduct.map
      (component η.hom E) (component η.hom F))

/-- This equivalence needs no idempotence, separation, or reconstruction result. -/
theorem isTensor_iff_square (η : omega B x ≅ omega B y) :
    IsTensor η ↔ Unital η ∧ TensorSquare η := by
  constructor
  · intro h
    refine ⟨h.unit, fun E F => ?_⟩
    apply tensor_fiber_ext
    intro m n
    exact h.pair (purePair E F) (E.germ x m) (F.germ x n)
  · rintro ⟨hu, hs⟩
    refine ⟨hu, ?_⟩
    intro E F H β v w
    have he : component η.hom (tensor E F) ((purePair E F).eval x v w) =
        (purePair E F).eval y (component η.hom E v) (component η.hom F w) :=
      LinearMap.congr_fun (hs E F) (v ⊗ₜ[R] w)
    rw [← β.factor, natural, he, β.factor]

end ArithmeticTensor.ESheaf
