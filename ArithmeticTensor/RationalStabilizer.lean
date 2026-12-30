module

public import ArithmeticTensor.Tropical
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Group.End

/-!
# Arithmetic Site stabilizers in the rank-one model (page 5)

The input is the ordered group and character in the description of a
point. This file treats the algebraic calculation after that description.
-/

@[expose] public section

open MaxTropical
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.RankOne

variable {H : AddSubgroup ℚ}

/-- The integral relation obtained by writing x/u as a fraction. -/
theorem commensurable (x u : H) (hu : u ≠ 0) :
    ∃ n m : ℤ, n ≠ 0 ∧ n • x = m • u := by
  have hu' : (u : ℚ) ≠ 0 := fun h => hu (Subtype.ext h)
  let r := (x : ℚ) / (u : ℚ)
  refine ⟨r.den, r.num, Int.ofNat_ne_zero.mpr r.den_ne_zero, ?_⟩
  apply Subtype.ext
  rw [AddSubgroup.coe_zsmul, AddSubgroup.coe_zsmul, zsmul_eq_mul, zsmul_eq_mul,
    Int.cast_natCast, ← Rat.den_mul_eq_num r, mul_assoc, show r * (u : ℚ) = x from
      div_mul_cancel₀ _ hu']

/-- Maps to an additive torsion-free group agree everywhere once they
agree at any one nonzero element. -/
theorem hom_ext {B : Type*} [AddCommGroup B] [HasUniqueDiv B]
    {f g : H →+ B} {u : H} (hu : u ≠ 0) (he : f u = g u) : f = g := by
  ext x
  obtain ⟨n, m, hn, h⟩ := commensurable x u hu
  apply (zsmul_right_inj hn).mp
  rw [← map_zsmul, ← map_zsmul, h, map_zsmul, map_zsmul, he]

def finite (x : H) : MaxPlus H := trop (x : WithBot H)

theorem finite_zero : finite (0 : H) = 1 := rfl

theorem finite_add (x y : H) : finite (x + y) = finite x * finite y := rfl

variable (χ : MaxPlus H →+* TropicalReal)

/-- Every finite scalar has an inverse, so its value is finite. -/
theorem value_ne_bot (x : H) : untrop (χ (finite x)) ≠ ⊥ := by
  intro h
  have he : χ (finite x) = 0 := untrop_injective h
  have hone : χ (finite x) * χ (finite (-x)) = 1 := by
    rw [← map_mul, ← finite_add, add_neg_cancel, finite_zero, map_one]
  rw [he, zero_mul] at hone
  exact zero_ne_one hone

def value (x : H) : ℝ := (untrop (χ (finite x))).unbot (value_ne_bot χ x)

theorem coe_value (x : H) : (value χ x : WithBot ℝ) = untrop (χ (finite x)) :=
  WithBot.coe_unbot _ _

/-- The restriction to finite scalars is an additive homomorphism. -/
def restriction : H →+ ℝ where
  toFun := value χ
  map_zero' := by
    apply WithBot.coe_injective
    rw [coe_value, finite_zero, map_one, untrop_one]
    rfl
  map_add' x y := by
    apply WithBot.coe_injective
    rw [coe_value, finite_add, map_mul, untrop_mul, WithBot.coe_add, coe_value, coe_value]

theorem dichotomy :
    Function.Injective (restriction χ) ∨ restriction χ = 0 := by
  by_cases h : Function.Injective (restriction χ)
  · exact Or.inl h
  unfold Function.Injective at h
  push Not at h
  obtain ⟨x, y, he, hne⟩ := h
  right
  apply hom_ext (sub_ne_zero.mpr hne)
  rw [map_sub, he, sub_self, AddMonoidHom.zero_apply]
/-- Ordered additive automorphisms preserving the character. Mathlib
writes composition of additive automorphisms as addition in AddAut. -/
def stabilizer : AddSubgroup (AddAut H) where
  carrier := {e | StrictMono e ∧ ∀ x, restriction χ (e x) = restriction χ x}
  zero_mem' := ⟨strictMono_id, fun _ => rfl⟩
  add_mem' {e f} he hf := ⟨he.1.comp hf.1, fun x => (he.2 _).trans (hf.2 x)⟩
  neg_mem' {e} he := by
    constructor
    · intro x y h
      change e.symm x < e.symm y
      rw [← he.1.lt_iff_lt, e.apply_symm_apply, e.apply_symm_apply]
      exact h
    · intro x
      change restriction χ (e.symm x) = restriction χ x
      rw [← he.2 (e.symm x), e.apply_symm_apply]

theorem restriction_eq_iff (x y : H) :
    restriction χ x = restriction χ y ↔ χ (finite x) = χ (finite y) := by
  change value χ x = value χ y ↔ _
  rw [← WithBot.coe_inj, coe_value, coe_value, untrop_inj_iff]

theorem restriction_zero_iff :
    restriction χ = 0 ↔ ∀ x, χ (finite x) = 1 := by
  constructor
  · intro h x
    have he : restriction χ x = restriction χ 0 := by rw [h]; rfl
    simpa only [finite_zero, map_one] using (restriction_eq_iff χ x 0).mp he
  · intro h
    apply AddMonoidHom.ext
    intro x
    have he := (restriction_eq_iff χ x 0).mpr ((h x).trans (h 0).symm)
    exact he.trans (map_zero _)

theorem mem_stabilizer (e : AddAut H) : e ∈ stabilizer χ ↔
    StrictMono e ∧ ∀ x, χ (finite (e x)) = χ (finite x) := by
  change (StrictMono e ∧ ∀ x, restriction χ (e x) = restriction χ x) ↔ _
  simp only [restriction_eq_iff]

theorem stabilizer_subsingleton (h : Function.Injective (restriction χ)) :
    Subsingleton (stabilizer χ) := by
  constructor
  intro e f
  apply Subtype.ext
  apply AddEquiv.ext
  intro x
  exact h ((e.property.2 x).trans (f.property.2 x).symm)

/-- The positive rational multipliers satisfying rH = H. -/
def scales (H : AddSubgroup ℚ) : Subgroup ℚˣ where
  carrier := {r | 0 < (r : ℚ) ∧ ∀ x : ℚ, (r : ℚ) * x ∈ H ↔ x ∈ H}
  one_mem' := ⟨one_pos, fun x => by rw [Units.val_one, one_mul]⟩
  mul_mem' {r s} hr hs := ⟨mul_pos hr.1 hs.1, fun x => by
    rw [Units.val_mul, mul_assoc, hr.2, hs.2]⟩
  inv_mem' {r} hr := by
    refine ⟨by rw [Units.val_inv_eq_inv_val]; exact inv_pos.mpr hr.1, fun x => ?_⟩
    rw [← hr.2 ((r⁻¹ : ℚˣ) * x), ← mul_assoc, Units.mul_inv, one_mul]

/-- A positive rational preserving H in both directions acts on H. -/
def dilate (r : scales H) : AddAut H where
  toFun x := ⟨(r.val : ℚ) * x, (r.property.2 x).mpr x.property⟩
  invFun y := ⟨((r⁻¹).val : ℚ) * y, ((r⁻¹).property.2 y).mpr y.property⟩
  left_inv x := by
    apply Subtype.ext
    change (↑(r.val⁻¹) : ℚ) * (↑r.val * (x : ℚ)) = _
    rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv y := by
    apply Subtype.ext
    change (↑r.val : ℚ) * (↑(r.val⁻¹) * (y : ℚ)) = _
    rw [← mul_assoc, Units.mul_inv, one_mul]
  map_add' x y := Subtype.ext (mul_add (r.val : ℚ) (x : ℚ) (y : ℚ))

theorem strictMono_dilate (r : scales H) : StrictMono (dilate r) :=
  fun x y h => mul_lt_mul_of_pos_left (show (x : ℚ) < (y : ℚ) from h) r.property.1

/-- Every order isomorphism between two rational models is a homothety. -/
theorem exists_ratio {K : AddSubgroup ℚ} [Nontrivial H] (e : H ≃+o K) :
    ∃ r : ℚ, 0 < r ∧ (∀ x : H, (e x : ℚ) = r * x) ∧ (∀ q : ℚ, q ∈ H ↔ r * q ∈ K) := by
  obtain ⟨u, hu⟩ := (exists_zero_lt : ∃ u : H, 0 < u)
  have hu' : (0 : ℚ) < u := hu
  have heu : (0 : ℚ) < (e u : ℚ) := show (0 : K) < e u from
    (map_zero e).ge.trans_lt (e.strictMono hu)
  let r := (e u : ℚ) / (u : ℚ)
  have hr : 0 < r := div_pos heu hu'
  let g : H →+ ℚ :=
    { toFun := fun x => r * (x : ℚ)
      map_zero' := mul_zero r
      map_add' := fun x y => mul_add r (x : ℚ) (y : ℚ) }
  have hg : K.subtype.comp e.toAddEquiv.toAddMonoidHom = g :=
    hom_ext hu.ne' (div_mul_cancel₀ _ hu'.ne').symm
  have hm (x : H) : (e x : ℚ) = r * x := DFunLike.congr_fun hg x
  refine ⟨r, hr, hm, fun q => ⟨fun h => hm ⟨q,h⟩ ▸ (e ⟨q,h⟩).property, fun h => ?_⟩⟩
  obtain ⟨y, hy⟩ := e.surjective ⟨r * q,h⟩
  have he : (y : ℚ) = q :=
    mul_left_cancel₀ hr.ne' ((hm y).symm.trans (congrArg Subtype.val hy))
  exact he ▸ y.property

/-- Every ordered automorphism has a single positive rational multiplier. -/
theorem exists_scale [Nontrivial H] (e : AddAut H) (he : StrictMono e) :
    ∃ r : scales H, dilate r = e := by
  let u : H ≃+o H := ⟨e, fun {_ _} => he.le_iff_le⟩
  obtain ⟨r, hr, hm, hmem⟩ := exists_ratio u
  refine ⟨⟨Units.mk0 r hr.ne', hr, fun x => (hmem x).symm⟩, ?_⟩
  exact AddEquiv.ext fun x => Subtype.ext (hm x).symm

theorem dilate_injective [Nontrivial H] :
    Function.Injective (dilate (H := H)) := by
  intro r s h
  obtain ⟨x, hx⟩ := (exists_zero_lt : ∃ a : H, 0 < a)
  have hx' : (0 : ℚ) < x := hx
  apply Subtype.ext
  apply Units.ext
  exact mul_right_cancel₀ hx'.ne' (congrArg (fun e : AddAut H => (e x : ℚ)) h)

/-- The homomorphism for a Boolean-valued character. -/
def scaleAction (hz : restriction χ = 0) :
    scales H →* Multiplicative (stabilizer χ) where
  toFun r := Multiplicative.ofAdd ⟨dilate r, strictMono_dilate r, fun _ => by rw [hz]; rfl⟩
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    apply AddEquiv.ext
    intro x
    exact Subtype.ext (one_mul (x : ℚ))
  map_mul' r s := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    apply AddEquiv.ext
    intro x
    exact Subtype.ext (mul_assoc (r.val : ℚ) (s.val : ℚ) (x : ℚ))

/-- In the Boolean case the stabilizer is the full group of positive scales. -/
def booleanStabilizer [Nontrivial H] (hz : restriction χ = 0) :
    scales H ≃* Multiplicative (stabilizer χ) := by
  apply MulEquiv.ofBijective (scaleAction χ hz)
  constructor
  · intro r s he
    exact dilate_injective (congrArg (fun e : Multiplicative (stabilizer χ) => e.toAdd.val) he)
  · intro e
    obtain ⟨r, hr⟩ := exists_scale e.toAdd.val e.toAdd.property.1
    exact ⟨r, Multiplicative.toAdd.injective (Subtype.ext hr)⟩

theorem booleanStabilizer_apply [Nontrivial H] (hz : restriction χ = 0)
    (r : scales H) (x : H) :
    (((booleanStabilizer χ hz r).toAdd.val x : H) : ℚ) = (r.val : ℚ) * (x : ℚ) := rfl

/-- The two alternatives in the rank-one stabilizer formula on page 5.
In max-plus notation the ordinary real zero is the multiplicative unit. -/
theorem classification [Nontrivial H] :
    (Function.Injective (fun x => χ (finite x)) ∧ Subsingleton (stabilizer χ)) ∨
    ((∀ x, χ (finite x) = 1) ∧ Nonempty (scales H ≃* Multiplicative (stabilizer χ))) := by
  rcases dichotomy χ with hi | hz
  · exact Or.inl ⟨fun x y he => hi ((restriction_eq_iff χ x y).mpr he),
      stabilizer_subsingleton χ hi⟩
  · exact Or.inr ⟨(restriction_zero_iff χ).mp hz, ⟨booleanStabilizer χ hz⟩⟩

/-- Extend an order-preserving additive map on finite scalars by minus infinity. -/
def character (f : H →+ ℝ) (hf : Monotone f) : MaxPlus H →+* TropicalReal where
  toFun x := trop (WithBot.map f (untrop x))
  map_zero' := rfl
  map_one' := by
    change trop (WithBot.map f ((0 : H) : WithBot H)) = _
    rw [WithBot.map_coe, map_zero]
    rfl
  map_add' x y := by rw [untrop_add, hf.withBot_map.map_max, trop_max]
  map_mul' x y := by rw [untrop_mul, WithBot.map_add, trop_add]

theorem restriction_character (f : H →+ ℝ) (hf : Monotone f) :
    restriction (character f hf) = f := by
  apply AddMonoidHom.ext
  intro x
  apply WithBot.coe_injective
  exact coe_value (character f hf) x

def boolean (H : AddSubgroup ℚ) : MaxPlus H →+* TropicalReal :=
  character 0 (fun _ _ _ => le_rfl)

def booleanScales (H : AddSubgroup ℚ) [Nontrivial H] :
    scales H ≃* Multiplicative (stabilizer (boolean H)) :=
  booleanStabilizer _ (restriction_character _ _)

def inclusion (H : AddSubgroup ℚ) : MaxPlus H →+* TropicalReal :=
  character ((Rat.castHom ℝ).toAddMonoidHom.comp H.subtype)
    (fun _ _ h => Rat.cast_mono h)

theorem inclusion_subsingleton (H : AddSubgroup ℚ) :
    Subsingleton (stabilizer (inclusion H)) := by
  apply stabilizer_subsingleton
  have he : restriction (inclusion H) = (Rat.castHom ℝ).toAddMonoidHom.comp H.subtype :=
    restriction_character _ (fun _ _ h => Rat.cast_mono h)
  rw [he]
  intro x y h
  exact Subtype.ext (Rat.cast_injective (show ((x : ℚ) : ℝ) = ((y : ℚ) : ℝ) from h))

end ArithmeticTensor.RankOne
