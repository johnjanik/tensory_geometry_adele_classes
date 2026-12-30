module

public import ArithmeticTensor.Sheaf
public import Mathlib.Topology.Germ
public import Mathlib.Topology.Algebra.Ring.Basic

/-!
# The sheaf of continuous semiring-valued functions

A scalar germ has a representative continuous on some neighborhood.
Translation is precomposition by the inverse action. Evaluation at the
center of a germ is unchanged by simultaneous translation.
-/

@[expose] public section

open Filter Topology
noncomputable section
universe u

namespace ArithmeticTensor.ContinuousScalars

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]

/-- The scalar stalk inside the ring of all function germs. -/
def stalk (R : Type) [CommSemiring R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]
    (x : X) : Subsemiring (Germ (𝓝 x) R) where
  carrier := {a | ∃ f : X → R, (∀ᶠ y in 𝓝 x, ContinuousAt f y) ∧ a = ↑f}
  zero_mem' := ⟨fun _ => 0, Eventually.of_forall (fun _ => continuousAt_const), rfl⟩
  one_mem' := ⟨fun _ => 1, Eventually.of_forall (fun _ => continuousAt_const), rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨fun y => f y + g y, (hf.and hg).mono fun _ h => h.1.add h.2, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨fun y => f y * g y, (hf.and hg).mono fun _ h => h.1.mul h.2, rfl⟩

variable {x y z : X} {s t : ∀ x : X, stalk R x}

/-- The germs in a local section are represented by a common function. -/
def Good (s : ∀ x : X, stalk R x) (x : X) : Prop :=
  ∃ f : X → R, (∀ᶠ y in 𝓝 x, ContinuousAt f y) ∧
    ∀ᶠ y in 𝓝 x, (s y).val = (f : Germ (𝓝 y) R)

theorem extend (a : stalk R x) : ∃ s, Good s x ∧ s x = a := by
  classical
  obtain ⟨f, hf, ha⟩ := a.property
  let v (y : X) : stalk R y :=
    if h : ∀ᶠ z in 𝓝 y, ContinuousAt f z then ⟨↑f, f, h, rfl⟩ else 0
  refine ⟨v, ⟨f, hf, ?_⟩, Subtype.ext ?_⟩
  · filter_upwards [eventually_eventually_nhds.mpr hf] with y hy
    simp only [v, dite_eq_left hy]
  · simp only [v, dite_eq_left hf, ha]

theorem agree (hs : Good s x) (ht : Good t x) (he : s x = t x) :
    ∀ᶠ y in 𝓝 x, s y = t y := by
  obtain ⟨f, _, hf⟩ := hs
  obtain ⟨g, _, hg⟩ := ht
  have hfg : f =ᶠ[𝓝 x] g := Germ.coe_eq.mp (hf.self_of_nhds.symm.trans
    ((congrArg Subtype.val he).trans hg.self_of_nhds))
  filter_upwards [hf, hg, eventually_eventually_nhds.mpr hfg] with y hy hz hw
  exact Subtype.ext (hy.trans ((Germ.coe_eq.mpr hw).trans hz.symm))

def charts (R : Type) [CommSemiring R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]
    (X : Type u) [TopologicalSpace X] : Charts (fun x : X => ↥(stalk R x)) where
  good := Good
  congr := by
    rintro s t x ⟨f, hf, hs⟩ he
    exact ⟨f, hf, (hs.and he).mono fun _ h => h.2 ▸ h.1⟩
  nearby := by
    rintro s x ⟨f, hf, hs⟩
    filter_upwards [eventually_eventually_nhds.mpr hf, eventually_eventually_nhds.mpr hs]
      with y hy hz using ⟨f, hy, hz⟩
  extend := extend
  agree := agree

variable [ContinuousConstSMul G X]

theorem pull_tendsto (g : G) (p : g • x = y) :
    Tendsto (fun z => g⁻¹ • z) (𝓝 y) (𝓝 x) := by
  have he : g⁻¹ • y = x := ((smul_eq_iff_eq_inv_smul g).mp p).symm
  simpa only [he] using (continuous_const_smul g⁻¹).tendsto y

def pull (R : Type) [CommSemiring R] (g : G) (p : g • x = y) :
    Germ (𝓝 x) R →+* Germ (𝓝 y) R where
  toFun a := a.compTendsto (fun z => g⁻¹ • z) (pull_tendsto g p)
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := Germ.inductionOn₂ a b fun _ _ => rfl
  map_mul' a b := Germ.inductionOn₂ a b fun _ _ => rfl

def tr (R : Type) [CommSemiring R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]
    (g : G) (p : g • x = y) : stalk R x →+* stalk R y :=
  ((pull R g p).comp (stalk R x).subtype).codRestrict (stalk R y) (by
    intro a
    obtain ⟨f, hf, ha⟩ := a.property
    refine ⟨fun z => f (g⁻¹ • z), ?_, ?_⟩
    · filter_upwards [(pull_tendsto g p).eventually hf] with z hz
      exact hz.comp (continuous_const_smul g⁻¹).continuousAt
    · change pull R g p a.val = _
      rw [ha]
      rfl)

theorem tr_good (g : G) (hs : Good s (g⁻¹ • x)) :
    Good (fun y => tr R g (smul_inv_smul g y) (s (g⁻¹ • y))) x := by
  obtain ⟨f, hf, hv⟩ := hs
  have ht := (continuous_const_smul g⁻¹).tendsto x
  refine ⟨fun z => f (g⁻¹ • z), ?_, ?_⟩
  · filter_upwards [ht.eventually hf] with z hz
    exact hz.comp (continuous_const_smul g⁻¹).continuousAt
  · filter_upwards [ht.eventually hv] with z hz
    change pull R g (smul_inv_smul g z) (s (g⁻¹ • z)).val = _
    rw [hz]
    rfl

/-- Continuous scalar germs supply the structure sheaf on the action groupoid. -/
def base (R : Type) [CommSemiring R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]
    (G X : Type u) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    Scalars R G X where
  O x := stalk R x
  charts := charts R X
  zero _ := ⟨fun _ => 0, Eventually.of_forall fun _ => continuousAt_const,
    Eventually.of_forall fun _ => rfl⟩
  one _ := ⟨fun _ => 1, Eventually.of_forall fun _ => continuousAt_const,
    Eventually.of_forall fun _ => rfl⟩
  add := by
    rintro s t x ⟨f, hf, hs⟩ ⟨g, hg, ht⟩
    refine ⟨fun z => f z + g z, (hf.and hg).mono fun _ h => h.1.add h.2, ?_⟩
    filter_upwards [hs, ht] with z hz hw
    exact congrArg₂ (· + ·) hz hw
  mul := by
    rintro s t x ⟨f, hf, hs⟩ ⟨g, hg, ht⟩
    refine ⟨fun z => f z * g z, (hf.and hg).mono fun _ h => h.1.mul h.2, ?_⟩
    filter_upwards [hs, ht] with z hz hw
    exact congrArg₂ (· * ·) hz hw
  tr g _ _ p := tr R g p
  tr_one x a := by
    apply Subtype.ext
    change pull R 1 (one_smul G x) a.val = a.val
    induction a.val using Germ.inductionOn with
    | h f =>
      change ((fun z => f ((1 : G)⁻¹ • z)) : Germ (𝓝 x) R) = _
      simp
  tr_mul g k x y z p q a := by
    apply Subtype.ext
    change pull R k q (pull R g p a.val) =
      pull R (k * g) (by rw [mul_smul, p, q]) a.val
    induction a.val using Germ.inductionOn with
    | h f =>
      change ((fun w => f (g⁻¹ • k⁻¹ • w)) : Germ (𝓝 z) R) =
        ((fun w => f ((k * g)⁻¹ • w)) : Germ (𝓝 z) R)
      simp only [mul_inv_rev, mul_smul]
  tr_good g _ _ h := tr_good g h
  ev x := Germ.valueRingHom.comp (stalk R x).subtype
  ev_tr g x y p a := by
    change (pull R g p a.val).value = a.val.value
    induction a.val using Germ.inductionOn with
    | h f =>
      change f (g⁻¹ • y) = f x
      rw [← p, inv_smul_smul]

/-- On an open set, a compatible family of germs is precisely the family
of germs of its continuous value function. -/
theorem sections_iff {U : Set X} (ho : IsOpen U) (s : ∀ x, stalk R x) :
    (∀ x ∈ U, Good s x) ↔
      ContinuousOn (fun y => (s y).val.value) U ∧
      ∀ x ∈ U, (s x).val = ((fun y => (s y).val.value) : Germ (𝓝 x) R) := by
  let f := fun y => (s y).val.value
  constructor
  · intro h
    have rep (x) (hx : x ∈ U) : ContinuousAt f x ∧ (s x).val = (f : Germ (𝓝 x) R) := by
      obtain ⟨g, hg, hs⟩ := h x hx
      have he : f =ᶠ[𝓝 x] g := hs.mono fun _ hy => congrArg Germ.value hy
      exact ⟨hg.self_of_nhds.congr he.symm, hs.self_of_nhds.trans he.germ_eq.symm⟩
    exact ⟨fun x hx => (rep x hx).1.continuousWithinAt, fun x hx => (rep x hx).2⟩
  · rintro ⟨hc, he⟩ x hx
    exact ⟨f, (ho.eventually_mem hx).mono fun _ hy => hc.continuousAt (ho.mem_nhds hy),
      (ho.eventually_mem hx).mono fun y hy => he y hy⟩

end ArithmeticTensor.ContinuousScalars
