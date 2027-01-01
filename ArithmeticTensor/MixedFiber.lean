module

public import ArithmeticTensor.MixedTensor
public import ArithmeticTensor.ContinuousSection

/-!
# Mixed tensors between evaluated fibers

The identification with linear maps commutes with scalar extension.
It sends diagonal transport of a tensor to conjugation of its map.
-/

@[expose] public section

open Filter Topology CategoryTheory
open scoped TensorProduct
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}
  {E F : ESheaf B} {x y : X}

variable [ContinuousConstSMul G X]

namespace Mixed

variable (hE : finiteLocallyFree B E) (F : ESheaf B)

def fiberContract (x : X) :
    (tensor (dual hE) F).fiber x →ₗ[R] (E.fiber x →ₗ[R] F.fiber x) :=
  (TensorProduct.lift LinearMap.smulRightₗ).comp
    ((TensorProduct.map (dualFiberEquiv hE x).toLinearMap LinearMap.id).comp
      (tensorComparison (dual hE) F x).symm.toLinearMap)

theorem fiberContract_pure (l : (dual hE).fiber x) (b : F.fiber x) (a : E.fiber x) :
    fiberContract hE F x (tensorComparison (dual hE) F x (l ⊗ₜ[R] b)) a =
      dualFiberEquiv hE x l a • b := by
  rw [fiberContract, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
  rfl

theorem fiberContract_germ (t : (tensor (dual hE) F).M x) (a : E.M x) :
    fiberContract hE F x ((tensor (dual hE) F).germ x t) (E.germ x a) =
      F.germ x (contract hE F x t a) := by
  change DualAt E x ⊗[B.O x] F.M x at t
  induction t using TensorProduct.inductionOn with
  | tmul l b =>
    rw [← merge_germ, contract_pure, map_smulₛₗ]
    exact (fiberContract_pure hE F _ _ _).trans
      (congrArg (· • F.germ x b) (dualEval_germ hE l a))
  | add _ _ ih it => simp only [map_add, LinearMap.add_apply, ih, it]

theorem fiberContract_tr (g : G) (p : g • x = y)
    (t : (tensor (dual hE) F).fiber x) (a : E.fiber x) :
    fiberContract hE F y ((tensor (dual hE) F).transport g p t) (E.transport g p a) =
      F.transport g p (fiberContract hE F x t a) := by
  obtain ⟨v, rfl⟩ := (tensorComparison (dual hE) F x).surjective t
  induction v using TensorProduct.inductionOn with
  | tmul l b =>
    rw [transport_tensor, TensorProduct.map_tmul, fiberContract_pure, fiberContract_pure,
      dualFiberEquiv_transport, map_smul]
  | add _ _ ih it => simp only [map_add, LinearMap.add_apply, ih, it]

theorem fiberContract_marked (t : unit B ⟶ tensor (dual hE) F) (x : X) :
    fiberContract hE F x (marked t x) = fiberMap (toMap hE F t) x := by
  apply fiber_ext
  intro m
  rw [underlying_marked, fiberContract_germ, fiberMap_germ]
  rfl

/-- Every evaluated linear map is represented by a unique mixed tensor. -/
def fiberEquiv (x : X) :
    (tensor (dual hE) F).fiber x ≃ₗ[R] (E.fiber x →ₗ[R] F.fiber x) := by
  let n := (LocalFrame.exists_at hE x).choose
  let L : LocalFrame E (Fin n) := (LocalFrame.exists_at hE x).choose_spec.choose
  have h : L.Valid x := (LocalFrame.exists_at hE x).choose_spec.choose_spec.self_of_nhds
  let inv : (E.fiber x →ₗ[R] F.fiber x) →ₗ[R] (tensor (dual hE) F).fiber x :=
    ∑ i, (((purePair (dual hE) F).eval x) ((dual hE).germ x (L.coord i x))).comp
      (LinearMap.applyₗ (E.germ x (L.vec i x)))
  have hi (u : E.fiber x →ₗ[R] F.fiber x) :
      inv u = ∑ i, tensorComparison (dual hE) F x
        ((dual hE).germ x (L.coord i x) ⊗ₜ[R] u (E.germ x (L.vec i x))) :=
    LinearMap.sum_apply _ _ _
  apply LinearEquiv.ofLinearMap (fiberContract hE F x) inv
  · apply LinearMap.ext
    intro u
    apply fiber_ext
    intro a
    change fiberContract hE F x (inv u) (E.germ x a) = u (E.germ x a)
    rw [hi, map_sum, LinearMap.sum_apply]
    conv_rhs => rw [← h.expand a, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [fiberContract_pure, map_smulₛₗ, map_smul]
    exact congrArg (· • _) (dualEval_germ hE (L.coord i x) a)
  · apply fiber_ext
    intro t
    change inv (fiberContract hE F x ((tensor (dual hE) F).germ x t)) =
      (tensor (dual hE) F).germ x t
    rw [hi]
    conv_rhs => rw [← sum_contract hE F h t, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [fiberContract_germ]
    exact merge_germ _ _

end Mixed

variable [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]
  {P Q : ESheaf (ContinuousScalars.base R G X)}

/-- Test an evaluated family of maps on the two bundles. Continuity is
read in the frames of the corresponding mixed tensor bundle. -/
theorem mixed_fiber_descends_iff (hP : finiteLocallyFree _ P) (hQ : finiteLocallyFree _ Q)
    (f : ∀ x, P.fiber x →ₗ[R] Q.fiber x) :
    (∃! t : unit _ ⟶ tensor (dual hP) Q,
      ∀ x, Mixed.fiberContract hP Q x (marked t x) = f x) ↔
      (tensor (dual hP) Q).ContinuousInFrames (fun x => (Mixed.fiberEquiv hP Q x).symm (f x)) ∧
      ∀ (g : G) (x : X) (a : P.fiber x),
        f (g • x) (P.transport g rfl a) = Q.transport g rfl (f x a) := by
  let T := tensor (dual hP) Q
  let v (x : X) := (Mixed.fiberEquiv hP Q x).symm (f x)
  have hv (x : X) : Mixed.fiberContract hP Q x (v x) = f x :=
    (Mixed.fiberEquiv hP Q x).apply_symm_apply _
  have ht (t : unit _ ⟶ T) :
      (∀ x, Mixed.fiberContract hP Q x (marked t x) = f x) ↔ ∀ x, marked t x = v x :=
    forall_congr' fun x => (Mixed.fiberEquiv hP Q x).eq_symm_apply.symm
  rw [existsUnique_congr ht, continuous_descends_iff
    (finiteLocallyFree_tensor (finiteLocallyFree_dual hP) hQ)]
  apply and_congr_right
  intro _
  constructor
  · intro he g x a
    rw [← hv, ← hv x, he g x]
    exact Mixed.fiberContract_tr hP Q g rfl (v x) a
  · intro he g x
    apply (Mixed.fiberEquiv hP Q (g • x)).injective
    apply LinearMap.ext
    intro b
    obtain ⟨a, rfl⟩ : ∃ a, P.transport g (rfl : g • x = g • x) a = b :=
      ⟨_, transport_inverse' P g rfl (inv_smul_smul g x) b⟩
    change Mixed.fiberContract hP Q (g • x) (v (g • x)) _ =
      Mixed.fiberContract hP Q (g • x) (T.transport g rfl (v x)) _
    rw [hv, he, Mixed.fiberContract_tr, hv]

end ArithmeticTensor.ESheaf
