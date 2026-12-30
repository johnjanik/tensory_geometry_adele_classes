module

public import ArithmeticTensor.ArithmeticValued

/-!
# Nonnegative real weights on the rational model of the Arithmetic Site

The restriction of a tropical character to finite elements is additive
and monotone. It is multiplication by one nonnegative real number in the
chosen rational coordinates. A change of coordinates has a single positive
rational ratio, and the character equation determines its effect on weights.
-/

@[expose] public section

open CategoryTheory MaxTropical
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor
namespace RankOne

variable {H K : AddSubgroup ℚ}

theorem restriction_mono (χ : MaxPlus H →+* TropicalReal) : Monotone (restriction χ) := by
  intro x y h
  have e : finite x + finite y = finite y := by
    apply untrop_injective
    rw [untrop_add]
    exact max_eq_right (WithBot.coe_le_coe.mpr h)
  have he := congrArg untrop (map_add χ (finite x) (finite y)).symm
  rw [e, untrop_add, ← coe_value, ← coe_value] at he
  exact WithBot.coe_le_coe.mp (max_eq_right_iff.mp he)

theorem restriction_injective :
    Function.Injective (restriction (H := H)) := by
  intro χ ψ h
  apply RingHom.ext
  intro a
  rcases ArithmeticSite.maxCases a with rfl | ⟨x, rfl⟩
  · rw [map_zero, map_zero]
  · apply untrop_injective
    exact (coe_value χ x).symm.trans
      ((congrArg (fun f : H →+ ℝ => (f x : WithBot ℝ)) h).trans (coe_value ψ x))

/-- The weight t on H sends q to t q. -/
def weightMap (H : AddSubgroup ℚ) (t : ℝ) : H →+ ℝ where
  toFun q := t * ((q : ℚ) : ℝ)
  map_zero' := by change t * ((0 : ℚ) : ℝ) = 0; rw [Rat.cast_zero, mul_zero]
  map_add' x y := by
    change t * (((x : ℚ) + (y : ℚ) : ℚ) : ℝ) = _
    rw [Rat.cast_add, mul_add]

theorem weightMap_mono (H : AddSubgroup ℚ) {t : ℝ} (ht : 0 ≤ t) :
    Monotone (weightMap H t) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Rat.cast_mono h) ht

theorem exists_weight [Nontrivial H] (χ : MaxPlus H →+* TropicalReal) :
    ∃ t : ℝ, 0 ≤ t ∧ restriction χ = weightMap H t := by
  obtain ⟨x, hx⟩ := (exists_zero_lt : ∃ x : H, 0 < x)
  have hx' : (0 : ℝ) < (x : ℚ) := Rat.cast_pos.mpr hx
  have hχ : 0 ≤ restriction χ x := (map_zero (restriction χ)).ge.trans (restriction_mono χ hx.le)
  exact ⟨restriction χ x / (x : ℚ), div_nonneg hχ hx'.le,
    hom_ext hx.ne' (div_mul_cancel₀ _ hx'.ne').symm⟩

theorem weightMap_injective (H : AddSubgroup ℚ) [Nontrivial H] :
    Function.Injective (weightMap H) := by
  obtain ⟨x, hx⟩ := (exists_zero_lt : ∃ x : H, 0 < x)
  have hx' : (0 : ℝ) < (x : ℚ) := Rat.cast_pos.mpr hx
  exact fun _ _ h => mul_right_cancel₀ hx'.ne' (DFunLike.congr_fun h x)

def ratioIso {r : ℚ} (hr : 0 < r) (h : ∀ q : ℚ, q ∈ H ↔ r * q ∈ K) : H ≃+o K where
  toFun x := ⟨r * x, (h x).mp x.property⟩
  invFun y := ⟨(y : ℚ) / r, (h _).mpr (by rw [mul_div_cancel₀ _ hr.ne']; exact y.property)⟩
  left_inv x := Subtype.ext (mul_div_cancel_left₀ (x : ℚ) hr.ne')
  right_inv y := Subtype.ext (mul_div_cancel₀ (y : ℚ) hr.ne')
  map_add' x y := Subtype.ext (mul_add r (x : ℚ) (y : ℚ))
  map_le_map_iff' := fun {x y} => mul_le_mul_iff_right₀ hr

end RankOne

namespace ArithmeticSite.Valued

open RankOne

theorem compatible_restriction (x y : Valued) (e : x.H.carrier ≃+o y.H.carrier) :
    (∀ a, y.χ ((RankGroup.ofOrderIso e).hom.onMax a) = x.χ a) ↔
    ∀ q, restriction y.χ (e q) = restriction x.χ q := by
  constructor
  · intro h q
    change value y.χ _ = value x.χ _
    rw [← WithBot.coe_inj, coe_value, coe_value, untrop_inj_iff]
    exact h (finite q)
  · intro h a
    rcases maxCases a with rfl | ⟨q, rfl⟩
    · rw [map_zero, map_zero, map_zero]
    · have he := h q
      change value y.χ _ = value x.χ _ at he
      rw [← WithBot.coe_inj, coe_value, coe_value, untrop_inj_iff] at he
      exact he

def weighted (H : RankGroup) (t : ℝ) (ht : 0 ≤ t) : Valued :=
  ⟨H, character (weightMap H.carrier t) (weightMap_mono _ ht)⟩

theorem weighted_restriction (H : RankGroup) (t : ℝ) (ht : 0 ≤ t) :
    restriction (weighted H t ht).χ = weightMap H.carrier t :=
  restriction_character _ (weightMap_mono _ ht)

theorem exists_weighted (x : Valued) : ∃ (t : ℝ) (ht : 0 ≤ t), x = weighted x.H t ht := by
  obtain ⟨t, ht, h⟩ := exists_weight x.χ
  exact ⟨t, ht, congrArg (Valued.mk x.H)
    (restriction_injective (h.trans (weighted_restriction x.H t ht).symm))⟩

theorem weighted_compatible (H K : RankGroup) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (e : H.carrier ≃+o K.carrier) :
    (∀ a, (weighted K s hs).χ ((RankGroup.ofOrderIso e).hom.onMax a) = (weighted H t ht).χ a) ↔
    ∀ q, s * ((e q : ℚ) : ℝ) = t * ((q : ℚ) : ℝ) := by
  refine (compatible_restriction (weighted H t ht) (weighted K s hs) e).trans ?_
  rw [weighted_restriction, weighted_restriction]
  exact Iff.rfl

/-- The same criterion covers the Boolean weight zero and all positive weights. -/
theorem weighted_arrow_iff (H K : RankGroup) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Nonempty ((weighted H t ht).Arrow (weighted K s hs)) ↔
      ∃ r : ℚ, 0 < r ∧ t = (r : ℝ) * s ∧
        ∀ q : ℚ, q ∈ H.carrier ↔ r * q ∈ K.carrier := by
  constructor
  · rintro ⟨⟨e, he⟩⟩
    change H.carrier ≃+o K.carrier at e
    obtain ⟨r, hr, hm, hmem⟩ := exists_ratio e
    refine ⟨r, hr, ?_, hmem⟩
    obtain ⟨x, hx⟩ := (exists_zero_lt : ∃ x : H.carrier, 0 < x)
    have eq := (weighted_compatible H K t s ht hs e).mp he x
    rw [hm, Rat.cast_mul, ← mul_assoc, mul_comm s] at eq
    exact mul_right_cancel₀ (show ((x : ℚ) : ℝ) ≠ 0 from (Rat.cast_pos.mpr hx).ne') eq.symm
  · rintro ⟨r, hr, h, hmem⟩
    let e := ratioIso hr hmem
    refine ⟨⟨e, (weighted_compatible H K t s ht hs e).mpr (fun x => ?_)⟩⟩
    change s * ((r * (x : ℚ) : ℚ) : ℝ) = t * ((x : ℚ) : ℝ)
    rw [Rat.cast_mul, ← mul_assoc, mul_comm s, h]

end ArithmeticSite.Valued
end ArithmeticTensor
