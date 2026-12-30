module

public import ArithmeticTensor.ArithmeticReconstruction
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring

/-!
# The example ℤ[1/p] on page 5

A positive multiplier preserving the subgroup in both directions has
both itself and its reciprocal in ℤ[1/p]. After clearing denominators the
two positive numerators multiply to a power of p. Primality forces each
numerator to be a power of p.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ArithmeticSite

open MaxTropical Opposite
open scoped ArithmeticTensor

namespace Prime

/-- The additive subgroup of rationals with a power of p as denominator. -/
def localized (p : ℕ) : AddSubgroup ℚ where
  carrier := {x | ∃ (n : ℕ) (a : ℤ), x * (p : ℚ) ^ n = (a : ℚ)}
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨n, a, ha⟩
    exact ⟨n, -a, by rw [neg_mul, ha, Int.cast_neg]⟩
  add_mem' := by
    rintro x y ⟨m, a, ha⟩ ⟨n, b, hb⟩
    refine ⟨m + n, a * (p : ℤ) ^ n + b * (p : ℤ) ^ m, ?_⟩
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← ha, ← hb, pow_add]
    ring

theorem one_mem (p : ℕ) : (1 : ℚ) ∈ localized p := ⟨0, 1, by simp⟩

instance (p : ℕ) : Nontrivial (localized p) :=
  ⟨⟨⟨1, one_mem p⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h : (1 : ℚ) = 0)⟩⟩

def model (p : ℕ) : RankGroup := { carrier := localized p }

variable {p : ℕ} (hp : Nat.Prime p)

theorem mul_mem_iff (p : ℕ) (x : ℚ) :
    (p : ℚ) * x ∈ localized p ↔ x ∈ localized p := by
  constructor
  · rintro ⟨n, a, h⟩
    exact ⟨n + 1, a, by rw [pow_succ, ← mul_assoc, mul_comm _ (p : ℚ), ← mul_assoc, h]⟩
  · rintro ⟨n, a, h⟩
    exact ⟨n, (p : ℤ) * a, by rw [mul_assoc, h, Int.cast_mul, Int.cast_natCast]⟩

def generator (hp : Nat.Prime p) : RankOne.scales (localized p) :=
  ⟨Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero),
    Nat.cast_pos.mpr hp.pos, mul_mem_iff p⟩

include hp in
theorem numerator (s : RankOne.scales (localized p)) :
    ∃ (n a : ℕ), (s.val : ℚ) * (p : ℚ) ^ n = (a : ℚ) := by
  have hs := (s.property.2 1).mpr (one_mem p)
  rw [mul_one] at hs
  obtain ⟨n, a, ha⟩ := hs
  have ha' : (0 : ℚ) < a :=
    ha ▸ mul_pos s.property.1 (pow_pos (Nat.cast_pos.mpr hp.pos) n)
  have hpos : 0 < a := by exact_mod_cast ha'
  exact ⟨n, a.toNat, by rw [ha, ← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]⟩

include hp in
theorem exists_power (s : RankOne.scales (localized p)) :
    ∃ k : ℤ, (s.val : ℚ) = (p : ℚ) ^ k := by
  obtain ⟨m, a, ha⟩ := numerator hp s
  obtain ⟨n, b, hb⟩ := numerator hp s⁻¹
  have hab : (p : ℚ) ^ (m + n) = (a : ℚ) * b := by
    rw [← ha, ← hb, pow_add, mul_mul_mul_comm (s.val : ℚ)]
    change _ = ((s.val : ℚ) * ↑(s.val⁻¹)) * _
    rw [Units.mul_inv, one_mul]
  have hdvd : a ∣ p ^ (m + n) := ⟨b, by exact_mod_cast hab⟩
  obtain ⟨k, _, h⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have h0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  refine ⟨(k : ℤ) - m, ?_⟩
  rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ h0), ha, h,
    Nat.cast_pow]

def powerMap (hp : Nat.Prime p) :
    Multiplicative ℤ →* RankOne.scales (localized p) where
  toFun k := generator hp ^ k.toAdd
  map_one' := zpow_zero _
  map_mul' k l := zpow_add _ k.toAdd l.toAdd

theorem powerMap_apply (k : Multiplicative ℤ) :
    ((powerMap hp k).val : ℚ) = (p : ℚ) ^ k.toAdd := by
  change (↑((generator hp ^ k.toAdd).val) : ℚ) = _
  rw [Subgroup.coe_zpow, Units.val_zpow_eq_zpow_val]
  rfl

/-- The positive multiplier group is p^ℤ, with the exponent unique. -/
def powers (hp : Nat.Prime p) : Multiplicative ℤ ≃* RankOne.scales (localized p) := by
  apply MulEquiv.ofBijective (powerMap hp)
  constructor
  · intro k l h
    have he : (p : ℚ) ^ k.toAdd = (p : ℚ) ^ l.toAdd := by
      rw [← powerMap_apply hp, ← powerMap_apply hp, h]
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    exact Multiplicative.toAdd.injective ((zpow_right_strictMono₀ hp').injective he)
  · intro s
    obtain ⟨k, hk⟩ := exists_power hp s
    exact ⟨Multiplicative.ofAdd k, Subtype.ext (Units.ext
      ((powerMap_apply hp (Multiplicative.ofAdd k)).trans hk.symm))⟩

/-- Tensor automorphisms at the Boolean-valued point, parametrized by the exponent. -/
def booleanAut (hp : Nat.Prime p) :
    Multiplicative ℤ ≃* Aut (Valued.boolean (model p)).fiber :=
  (powers hp).trans (Valued.booleanTensorAut (model p)).symm

/-- Under the tensor classification, exponent k has multiplier p^k.
This includes negative powers. -/
theorem booleanAut_scale (k : ℤ) :
    ((Valued.booleanTensorAut (model p) (booleanAut hp (Multiplicative.ofAdd k))).val : ℚ) =
      (p : ℚ) ^ k :=
  (congrArg (fun s : RankOne.scales (localized p) => (s.val : ℚ))
    ((Valued.booleanTensorAut (model p)).apply_symm_apply (powers hp (Multiplicative.ofAdd k)))).trans
    (powerMap_apply hp (Multiplicative.ofAdd k))

theorem inclusionAut (p : ℕ) : Subsingleton (Aut (Valued.inclusion (model p)).fiber) :=
  Valued.inclusionTensorAut _

end Prime
end ArithmeticTensor.ArithmeticSite
