module

public import ArithmeticTensor.DualCharts

/-!
# The finite locally free dual and its transport

On covectors pull back the argument by the inverse arrow and transport
the scalar value forward. Evaluation then commutes with every arrow.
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

private theorem tr_identity (E : ESheaf B) (g : G) (h : g = 1)
    (p : g • x = x) (m : E.M x) : E.tr g p m = m := by
  subst g
  exact E.tr_one _ _

theorem tr_inverse (E : ESheaf B) (g : G) (p : g • x = y) (q : g⁻¹ • y = x) (m : E.M x) :
    E.tr g⁻¹ q (E.tr g p m) = m := by
  rw [E.tr_mul]
  exact tr_identity E _ (inv_mul_cancel g) _ m

theorem tr_inverse' (E : ESheaf B) (g : G) (p : g • x = y) (q : g⁻¹ • y = x) (m : E.M y) :
    E.tr g p (E.tr g⁻¹ q m) = m := by
  rw [E.tr_mul]
  exact tr_identity E _ (mul_inv_cancel g) _ m

theorem tr_surjective (E : ESheaf B) (g : G) (p : g • x = y) :
    Function.Surjective (E.tr g p) := by
  subst y
  exact fun m => ⟨_, E.tr_inverse' g rfl (inv_smul_smul g x) m⟩

namespace Dual

def push (E : ESheaf B) (g : G) (p : g • x = y) :
    DualAt E x →ₛₗ[B.tr g p] DualAt E y where
  toFun l :=
    { toFun := fun m => B.tr g p (l (E.tr g⁻¹ (by rw [← p, inv_smul_smul]) m))
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intro c m
        rw [map_smulₛₗ, map_smul, smul_eq_mul, map_mul, smul_eq_mul]
        exact congrArg (· * _) ((unit B).tr_inverse' g p (by rw [← p, inv_smul_smul]) c) }
  map_add' l t := LinearMap.ext fun m => map_add (B.tr g p) _ _
  map_smul' c l := LinearMap.ext fun m => map_mul (B.tr g p) _ _

theorem push_apply (g : G) (p : g • x = y) (l : DualAt E x) (m : E.M x) :
    push E g p l (E.tr g p m) = B.tr g p (l m) := by
  change B.tr g p (l (E.tr g⁻¹ _ (E.tr g p m))) = _
  rw [tr_inverse]

theorem push_one (l : DualAt E x) : push E 1 (one_smul G x) l = l := by
  apply LinearMap.ext
  intro m
  simpa only [E.tr_one, B.tr_one] using push_apply 1 (one_smul G x) l m

theorem push_mul (g k : G) {z : X} (p : g • x = y) (q : k • y = z) (l : DualAt E x) :
    push E k q (push E g p l) = push E (k * g) (by rw [mul_smul, p, q]) l := by
  apply LinearMap.ext
  intro m
  obtain ⟨n, rfl⟩ := E.tr_surjective k q m
  obtain ⟨v, rfl⟩ := E.tr_surjective g p n
  rw [push_apply, push_apply, B.tr_mul, E.tr_mul, push_apply]

variable [ContinuousConstSMul G X]

theorem push_good (g : G) {s} (hs : Good E s (g⁻¹ • x)) :
    Good E (fun y => push E g (smul_inv_smul g y) (s (g⁻¹ • y))) x := by
  filter_upwards [(continuous_const_smul g⁻¹).continuousAt.eventually hs] with y hy
  intro t ht
  let u (z : X) := E.tr g⁻¹ (inv_smul_smul g z) (t (g • z))
  have hu : E.charts.good u (g⁻¹ • y) := by
    have h : E.charts.good t ((g⁻¹)⁻¹ • (g⁻¹ • y)) := by simpa using ht
    have aux (k : G) (e : k = g) (p : ∀ z : X, g⁻¹ • (k • z) = z) :
        (fun z => E.tr g⁻¹ (p z) (t (k • z))) = u := by
      subst k
      rfl
    rw [← aux _ (inv_inv g) (smul_inv_smul g⁻¹)]
    exact E.tr_good g⁻¹ h
  apply B.charts.congr (B.tr_good g (hy u hu))
  apply Eventually.of_forall
  intro z
  have he (w z : X) (p : g • w = z) :
      B.tr g p (s w (u w)) = push E g p (s w) (t z) := by
    subst z
    rfl
  exact he _ _ _

end Dual

variable [ContinuousConstSMul G X]

/-- The sheaf of linear forms, for E finite locally free. -/
abbrev dual (hE : finiteLocallyFree B E) : ESheaf B where
  M := DualAt E
  charts := Dual.charts hE
  zero := Dual.zero E
  add := Dual.Good.add
  scale := Dual.Good.scale
  tr g _ _ p := Dual.push E g p
  tr_one _ := Dual.push_one
  tr_mul g k _ _ _ p q l := Dual.push_mul g k p q l
  tr_good g _ _ h := Dual.push_good g h

def dualPair (hE : finiteLocallyFree B E) : Pairing (dual hE) E (unit B) where
  app _ := LinearMap.id
  good {s _ x} hs ht := (show Dual.Good E s x from hs).self_of_nhds _ ht
  equiv g _ _ p l m := Dual.push_apply g p l m

/-- The inverse-transpose formula on scalar germs. -/
theorem dual_transport (hE : finiteLocallyFree B E) (g : G) (p : g • x = y)
    (q : g⁻¹ • y = x) (l : DualAt E x) (m : E.M y) :
    (dual hE).tr g p l m = B.tr g p (l (E.tr g⁻¹ q m)) := rfl

theorem finiteLocallyFree_dual (hE : finiteLocallyFree B E) :
    finiteLocallyFree B (dual hE) := by
  apply LocalFrame.of_frames
  intro x
  obtain ⟨n, L, hl⟩ := LocalFrame.exists_at hE x
  let D : LocalFrame (dual hE) (Fin n) :=
    ⟨L.coord, fun i y => LinearMap.applyₗ (L.vec i y)⟩
  refine ⟨Fin n, inferInstance, inferInstance, D, ?_⟩
  filter_upwards [hl, eventually_eventually_nhds.mpr hl] with y hy hn
  refine ⟨fun i => ?_, fun i s hs => ?_, fun i j => ?_, fun l => hy.dual_expand l⟩
  · exact hn.mono fun z hz _ hs => hz.read i hs
  · exact (show Dual.Good E s y from hs).self_of_nhds _ (hy.good i)
  · change L.coord j y (L.vec i y) = _
    simp only [hy.delta, @eq_comm _ j i]

end ArithmeticTensor.ESheaf
