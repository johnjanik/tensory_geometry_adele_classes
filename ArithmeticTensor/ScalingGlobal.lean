module

public import ArithmeticTensor.ArithmeticFree
public import ArithmeticTensor.ScalingInitialSlope
public import ArithmeticTensor.ScalingConstants

/-!
# The half-line section semiring

Each integral chart is either zero everywhere or has a supporting
affine term realizing its right germ. For a unit and its inverse these
supporting lines force local affine equalities to propagate along
the connected ray.
-/

@[expose] public section

open Filter Topology MaxTropical
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.FiniteFree
open ScalingSite

abbrev Global := ↥(functions whole)

namespace Global

def ev (t : Ray) : Global →+* TropicalReal where
  toFun s := s.val ⟨t, trivial⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def includeConst : TropicalReal →+* Global where
  toFun := constant whole
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def act (n : ℕ+) : Global →+* Global := pull (scale n)

theorem ev_act (n : ℕ+) (x : Global) (t : Ray) : ev t (act n x) = ev (dil n t) x := rfl

@[ext] theorem ext {s r : Global} (e : ∀ t, ev t s = ev t r) : s = r :=
  Subtype.ext (funext fun x => e x.val)

def fn (s : Global) (t : Ray) := ev t s

theorem local_chart (s : Global) (t : Ray) :
    ∃ g, Chart g ∧ fn s =ᶠ[𝓝 t] g := by
  obtain ⟨U,g,hu,hg,e⟩ := s.property ⟨t,trivial⟩
  have h : ∀ᶠ y in 𝓝 t, y ∈ U.opens := U.opens.isOpen.mem_nhds hu
  exact ⟨g,hg,h.mono fun y hy => e ⟨y,trivial⟩ hy⟩

theorem continuous_fn (s : Global) : Continuous (fn s) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨_,hg,e⟩ := local_chart s t
  exact hg.continuous.continuousAt.congr e.symm

theorem affine_ne (a : ℝ) (k : ℤ) (t : Ray) : affine a k t ≠ 0 :=
  (unitT (a + k * (t : ℝ))).ne_zero

theorem translate (a : ℝ) (k : ℤ) (t : Ray) :
    (fun y => affine a k (t+y)) = line (a + k * (t : ℝ)) k := by
  funext y
  simp only [affine, line, NNReal.coe_add, mul_add, add_assoc]

theorem support {g : Ray → TropicalReal} (hg : Chart g) (t : Ray) :
    g = 0 ∨ ∃ a k, affine a k ≤ g ∧
      (fun y => g (t+y)) =ᶠ[𝓝 (0 : Ray)] fun y => affine a k (t+y) := by
  induction hg with
  | zero => exact Or.inl rfl
  | line a k => exact Or.inr ⟨a,k,le_rfl,.refl _ _⟩
  | @sup f g _ _ ih jh =>
    rcases ih with rfl | ⟨a,k,ha,hf⟩
    · rwa [zero_add]
    rcases jh with rfl | ⟨b,l,hb,hg⟩
    · rw [add_zero]; exact Or.inr ⟨a,k,ha,hf⟩
    right
    rw [translate] at hf hg
    rcases le_total (LexScalar.finite (a + k * (t : ℝ)) (k : ℝ))
        (LexScalar.finite (b + l * (t : ℝ)) (l : ℝ)) with h | h
    · refine ⟨b,l,fun x => (hb x).trans (le_max_right (f x) (g x)), ?_⟩
      rw [translate]
      filter_upwards [hf,hg,LexScalar.line_le_near h] with y he hd hy
      rw [Pi.add_apply, he, hd]
      exact max_eq_right hy
    · refine ⟨a,k,fun x => (ha x).trans (le_max_left (f x) (g x)), ?_⟩
      rw [translate]
      filter_upwards [hf,hg,LexScalar.line_le_near h] with y he hd hy
      rw [Pi.add_apply, he, hd]
      exact max_eq_left hy

theorem support_of_germ {g : Ray → TropicalReal} (hg : Chart g)
    {a : ℝ} {k : ℤ} {t : Ray} (e : g =ᶠ[𝓝 t] affine a k) : affine a k ≤ g := by
  rcases support hg t with rfl | ⟨b,l,hb,h⟩
  · exact (affine_ne _ _ _ e.eq_of_nhds.symm).elim
  have ht : Tendsto (fun y => t+y) (𝓝 (0 : Ray)) (𝓝 t) := by
    have h : Continuous (fun y : Ray => t+y) := continuous_const.add continuous_id
    simpa using h.tendsto 0
  have eq := (e.comp_tendsto ht).symm.trans h
  change (fun y => affine a k (t+y)) =ᶠ[𝓝 (0 : Ray)] fun y => affine b l (t+y) at eq
  rw [translate, translate] at eq
  obtain ⟨hv, hk⟩ := LexScalar.line_unique eq
  obtain rfl : k = l := Int.cast_injective hk
  obtain rfl : a = b := add_right_cancel hv
  exact hb

theorem zero_of_eval {s : Global} {t : Ray} (h : ev t s = 0) : s = 0 := by
  let Z := {x | fn s x = 0}
  have ho : IsOpen Z := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨g,hg,e⟩ := local_chart s x
    rcases support hg x with rfl | ⟨a,k,_,he⟩
    · exact e
    have h0 := he.eq_of_nhds
    simp only [add_zero] at h0
    exact (affine_ne a k x (h0.symm.trans (e.eq_of_nhds.symm.trans hx))).elim
  have hc : IsClopen Z := ⟨isClosed_eq (continuous_fn s) continuous_const, ho⟩
  have hz := hc.eq_univ ⟨t,h⟩
  exact ext fun x => (show x ∈ Z by rw [hz]; trivial)

instance : Nontrivial Global :=
  ⟨0, 1, fun h => zero_ne_one (α := TropicalReal) (congrArg (ev 0) h)⟩

instance : Idempotent Global := ⟨fun _ => ext fun _ => MaxTropical.add_self _⟩

instance : NoZeroDivisors Global where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have e := congrArg (ev 0) h
    rw [map_mul, map_zero, mul_eq_zero] at e
    exact e.imp zero_of_eval zero_of_eval
theorem affine_inv (a : ℝ) (k : ℤ) (t : Ray) :
    affine a k t * affine (-a) (-k) t = 1 := by
  change valT (a + k * (t : ℝ)) * valT (-a + (-k : ℤ) * (t : ℝ)) = 1
  rw [← valT_add, Int.cast_neg, neg_mul, ← neg_add, add_neg_cancel, valT_zero]

theorem inverse_bounds {x y a b : TropicalReal} (h : x*y = 1) (k : a*b = 1)
    (ha : a ≤ x) (hb : b ≤ y) : x = a := by
  have e : y + b = y := max_eq_left hb
  have t := congrArg (fun z => x * z * a) e
  simp only [mul_add, add_mul, h, one_mul, mul_assoc x b, mul_comm b a, k, mul_one] at t
  exact (show a + x = x from max_eq_right ha).symm.trans t

theorem unit_affine (u : Globalˣ) : ∃ a k, fn u = affine a k := by
  let x := fn u.val
  let y := fn u.inv
  have xy (t) : x t * y t = 1 := by
    change ev t u.val * ev t u.inv = 1
    rw [← map_mul, u.val_inv, map_one]
  obtain ⟨g,hg,eg⟩ := local_chart u 0
  rcases support hg 0 with rfl | ⟨a,k,_,h⟩
  · exact (u.ne_zero (zero_of_eval (t := 0) eg.eq_of_nhds)).elim
  simp only [zero_add] at h
  have init : x =ᶠ[𝓝 0] affine a k := eg.trans h
  let Z : Set Ray := {t | x =ᶠ[𝓝 t] affine a k}
  have ho : IsOpen Z := isOpen_iff_mem_nhds.mpr fun _ ht => eventually_eventually_nhds.mpr ht
  have hc : IsClosed Z := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    obtain ⟨p,hp,ep⟩ := local_chart u t
    obtain ⟨q,hq,eq⟩ := local_chart u.inv t
    have hp' : ∀ᶠ z in 𝓝 t, x =ᶠ[𝓝 z] p := eventually_eventually_nhds.mpr ep
    have hq' : ∀ᶠ z in 𝓝 t, y =ᶠ[𝓝 z] q := eventually_eventually_nhds.mpr eq
    filter_upwards [hp',hq'] with z ez fz
    intro hz
    change x =ᶠ[𝓝 z] affine a k at hz
    have inv : y =ᶠ[𝓝 z] affine (-a) (-k) := by
      filter_upwards [hz] with r hr
      have e := xy r
      rw [hr] at e
      exact (unitT (a + k * (r : ℝ))).isUnit.mul_left_cancel
        (e.trans (affine_inv a k r).symm)
    have h₁ := support_of_germ hp (ez.symm.trans hz)
    have h₂ := support_of_germ hq (fz.symm.trans inv)
    apply ht
    change x =ᶠ[𝓝 t] affine a k
    filter_upwards [ep,eq] with r hr hs
    exact inverse_bounds (xy r) (affine_inv a k r) ((h₁ r).trans_eq hr.symm) ((h₂ r).trans_eq hs.symm)
  have hu := IsClopen.eq_univ (s := Z) ⟨hc,ho⟩ ⟨0,init⟩
  refine ⟨a,k,funext fun t => ?_⟩
  have ht : x =ᶠ[𝓝 t] affine a k := (show t ∈ Z by rw [hu]; trivial)
  exact ht.eq_of_nhds

theorem invariant (n : ℕ+) (hn : 1 < (n : ℕ)) (s : Global) (h : s = act n s) :
    s = includeConst (ev 0 s) := by
  let b : Ray := (n : ℕ)
  have hb : 1 < b := Nat.one_lt_cast.mpr hn
  have hpos : 0 < b := lt_trans zero_lt_one hb
  refine ext fun t => ?_
  have l : Tendsto (fun k : ℕ => b⁻¹ ^ k * t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr hpos.le) (inv_lt_one_of_one_lt₀ hb)).mul_const t
  have e (k : ℕ) : fn s (b⁻¹ ^ k * t) = fn s t := by
    induction k with
    | zero => simp
    | succ k ih =>
      have r := congrArg (ev (b⁻¹ ^ (k+1) * t)) h
      rw [ev_act] at r
      have d : dil n (b⁻¹ ^ (k+1) * t) = b⁻¹ ^ k * t := by
        change b * _ = _
        rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      rw [d] at r
      exact r.trans ih
  have c := ((continuous_fn s).tendsto 0).comp l
  rw [show fn s ∘ (fun k : ℕ => b⁻¹ ^ k * t) = (fun _ => fn s t) from funext e] at c
  exact tendsto_nhds_unique tendsto_const_nhds c
def shift (k : ℤ) : Global := chartOn whole (chartLine 0 k)

theorem ev_shift (t : Ray) (k : ℤ) : ev t (shift k) = valT ((k : ℝ) * t) := by
  change valT ((0 : ℝ) + k * (t : ℝ)) = _
  rw [zero_add]

theorem shift_factor (u : Globalˣ) :
    ∃! k : ℤ, (u : Global) = includeConst (ev 0 u) * shift k := by
  obtain ⟨a,k,h⟩ := unit_affine u
  have hu (t : Ray) : ev t u = valT (a + k * (t : ℝ)) := congrFun h t
  have h0 : ev 0 u = valT a := by rw [hu]; simp
  refine ⟨k, ext fun t => ?_, fun j hj => ?_⟩
  · rw [map_mul, ev_shift, hu, h0, valT_add]
    rfl
  · have e := congrArg (ev 1) hj
    rw [map_mul, ev_shift, hu, h0, show ev 1 (includeConst (valT a)) = valT a from rfl,
      ← valT_add, NNReal.coe_one, mul_one, mul_one] at e
    exact Int.cast_injective (add_left_cancel (valT_injective e)).symm

theorem rigid (n : ℕ+) (hn : 1 < (n : ℕ)) (s : Global) (u v : TropicalRealˣ)
    (h : s * includeConst u = includeConst v * act n s) : s = includeConst (ev 0 s) := by
  rcases ArithmeticSite.maxCases (ev 0 s) with he | ⟨a,he⟩
  · rw [he, map_zero]; exact zero_of_eval he
  have e := congrArg (ev 0) h
  rw [map_mul, map_mul, ev_act, show dil n 0 = 0 by simp [dil], he, mul_comm _ (trop _)] at e
  have eq : (u : TropicalReal) = v := (unitT a).isUnit.mul_left_cancel e
  rw [eq, mul_comm s] at h
  exact invariant n hn s ((v.isUnit.map includeConst).mul_left_cancel h)

end Global

open Global

def scaling : Split Global TropicalReal act where
  red := ev 0
  lift := includeConst
  retract _ := rfl
  reduce n x := by rw [ev_act, show dil n 0 = 0 by simp [dil]]
  fixed _ _ := rfl
  shift := shift
  zero := ext fun t => by rw [ev_shift, Int.cast_zero, zero_mul, valT_zero, map_one]
  add a b := ext fun t => by
    rw [map_mul, ev_shift, ev_shift, ev_shift, Int.cast_add, add_mul, valT_add]
  scale n b := ext fun t => by
    rw [ev_act, ev_shift, ev_shift, dil, NNReal.coe_mul, NNReal.coe_natCast, Int.cast_mul,
      Int.cast_natCast, mul_comm ((n : ℕ) : ℝ) (b : ℝ), mul_assoc]
  residue b := by rw [ev_shift, NNReal.coe_zero, mul_zero, valT_zero]
  factor := shift_factor
  rigid := rigid

abbrev ScalingFree := System ℕ+ Global act

def scalingEquivalence : ScalingFree ≌ Rep D TropicalReal := scaling.equivalence

end ArithmeticTensor.FiniteFree
