module

public import ArithmeticTensor.DualSheaf

/-! # Duality commutes with evaluation on finite locally free objects -/

@[expose] public section

open Filter Topology CategoryTheory
open scoped TensorProduct
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}
  {E F : ESheaf B} {x y : X}

theorem unitEquiv_germ (B : Scalars R G X) (x : X) (a : B.O x) :
    unitEquiv B x ((unit B).germ x a) = B.ev x a := by
  let ev : B.O x →ₛₗ[B.ev x] R :=
    { B.ev x with map_smul' := fun c b => map_mul (B.ev x) c b }
  exact desc_germ (E := unit B) (x := x) ev a

theorem unitEquiv_transport (B : Scalars R G X) (g : G) (p : g • x = y)
    (a : (unit B).fiber x) :
    unitEquiv B y ((unit B).transport g p a) = unitEquiv B x a := by
  have h : (unitEquiv B y).toLinearMap.comp ((unit B).transport g p) =
      (unitEquiv B x).toLinearMap := by
    apply fiber_ext
    intro m
    rw [LinearMap.comp_apply, transport_germ, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      unitEquiv_germ, unitEquiv_germ]
    exact B.ev_tr g p m
  exact LinearMap.congr_fun h a

variable [ContinuousConstSMul G X]

/-- The canonical evaluation map on the two fibers. -/
def dualEval (hE : finiteLocallyFree B E) (x : X) :
    (dual hE).fiber x →ₗ[R] (E.fiber x →ₗ[R] R) :=
  ((dualPair hE).eval x).compr₂ (unitEquiv B x).toLinearMap

theorem dualEval_germ (hE : finiteLocallyFree B E) (l : DualAt E x) (m : E.M x) :
    dualEval hE x ((dual hE).germ x l) (E.germ x m) = B.ev x (l m) := by
  change unitEquiv B x ((dualPair hE).eval x ((dual hE).germ x l) (E.germ x m)) = _
  rw [Pairing.eval_germ, unitEquiv_germ]
  rfl

/-- A local frame supplies an inverse, while the forward map is intrinsic. -/
def dualFiberEquiv (hE : finiteLocallyFree B E) (x : X) :
    (dual hE).fiber x ≃ₗ[R] (E.fiber x →ₗ[R] R) := by
  let n := (LocalFrame.exists_at hE x).choose
  let L : LocalFrame E (Fin n) := (LocalFrame.exists_at hE x).choose_spec.choose
  have h : L.Valid x := (LocalFrame.exists_at hE x).choose_spec.choose_spec.self_of_nhds
  let inv : (E.fiber x →ₗ[R] R) →ₗ[R] (dual hE).fiber x :=
    ∑ i, (LinearMap.applyₗ (E.germ x (L.vec i x))).smulRight ((dual hE).germ x (L.coord i x))
  have hi (v : E.fiber x →ₗ[R] R) :
      inv v = ∑ i, v (E.germ x (L.vec i x)) • (dual hE).germ x (L.coord i x) :=
    LinearMap.sum_apply _ _ _
  apply LinearEquiv.ofLinearMap (dualEval hE x) inv
  · apply LinearMap.ext
    intro v
    apply fiber_ext
    intro m
    change dualEval hE x (inv v) (E.germ x m) = v (E.germ x m)
    rw [hi, map_sum, LinearMap.sum_apply]
    conv_rhs => rw [← h.expand m, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul (dualEval hE x), LinearMap.smul_apply, dualEval_germ, map_smulₛₗ, map_smul]
    exact mul_comm _ _
  · apply fiber_ext
    intro l
    change inv (dualEval hE x ((dual hE).germ x l)) = (dual hE).germ x l
    rw [hi]
    conv_rhs => rw [← h.dual_expand l, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [dualEval_germ, map_smulₛₗ]

theorem dualFiberEquiv_transport (hE : finiteLocallyFree B E) (g : G) (p : g • x = y)
    (l : (dual hE).fiber x) (m : E.fiber x) :
    dualFiberEquiv hE y ((dual hE).transport g p l) (E.transport g p m) =
      dualFiberEquiv hE x l m := by
  change unitEquiv B y ((dualPair hE).eval y _ _) = unitEquiv B x ((dualPair hE).eval x l m)
  rw [← Pairing.eval_transport, unitEquiv_transport]

omit [ContinuousConstSMul G X] in
theorem transport_inverse' (E : ESheaf B) (g : G) (p : g • x = y) (q : g⁻¹ • y = x)
    (m : E.fiber y) : E.transport g p (E.transport g⁻¹ q m) = m := by
  have h : (E.transport g p).comp (E.transport g⁻¹ q) = LinearMap.id := by
    apply fiber_ext
    intro v
    rw [LinearMap.comp_apply, transport_germ, transport_germ, E.tr_inverse', LinearMap.id_apply]
  exact LinearMap.congr_fun h m

/-- On evaluated fibers the covariant factor acts by precomposition with
the inverse transport, the coordinate-free inverse transpose. -/
theorem dualFiber_inverse_transpose (hE : finiteLocallyFree B E) (g : G) (p : g • x = y)
    (q : g⁻¹ • y = x) (l : (dual hE).fiber x) :
    dualFiberEquiv hE y ((dual hE).transport g p l) =
      (dualFiberEquiv hE x l).comp (E.transport g⁻¹ q) := by
  apply LinearMap.ext
  intro m
  simpa only [E.transport_inverse', LinearMap.comp_apply] using
    dualFiberEquiv_transport hE g p l (E.transport g⁻¹ q m)

end ArithmeticTensor.ESheaf
