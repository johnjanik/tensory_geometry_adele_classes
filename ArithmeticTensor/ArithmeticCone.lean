module

public import ArithmeticTensor.ArithmeticFlat
public import ArithmeticTensor.RationalStabilizer
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Ring

/-! # The arithmetic point attached to a nonzero ordered subgroup of ℚ -/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ArithmeticSite

/-- A concrete model for a nonzero ordered abelian group of rank one. -/
structure RankGroup where
  carrier : AddSubgroup ℚ
  [nonzero : Nontrivial carrier]

attribute [instance] RankGroup.nonzero

/-- The multiplier in the rational model. -/
def weight (n : ℕ+) : ℚ := (n : ℕ)

theorem weight_pos (n : ℕ+) : 0 < weight n := Nat.cast_pos.mpr n.pos

theorem weight_ne (n : ℕ+) : weight n ≠ 0 := (weight_pos n).ne'

theorem weight_injective : Function.Injective weight :=
  fun _ _ e => PNat.coe_injective (Nat.cast_injective e)

@[simp] theorem weight_one : weight 1 = 1 := by simp [weight]

@[simp] theorem weight_mul (m n : ℕ+) : weight (m * n) = weight m * weight n := by
  simp [weight]

theorem weight_of_pos {k : ℤ} (hk : 0 < k) : ∃ n : ℕ+, weight n = k := by
  refine ⟨⟨k.toNat, by omega⟩, ?_⟩
  change (k.toNat : ℚ) = _
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hk.le]

namespace RankGroup

variable (H : RankGroup)

def Positive := {x : ℚ // x ∈ H.carrier ∧ 0 < x}

namespace Positive

def val {H : RankGroup} (x : H.Positive) : ℚ := x.1

variable {H : RankGroup}

theorem mem (x : H.Positive) : x.val ∈ H.carrier := x.2.1
theorem pos (x : H.Positive) : 0 < x.val := x.2.2

@[ext] theorem ext {x y : H.Positive} (h : x.val = y.val) : x = y := Subtype.ext h

def times (n : ℕ+) (x : H.Positive) : H.Positive :=
  ⟨weight n * x.val, by
    rw [weight, ← nsmul_eq_mul]
    exact H.carrier.nsmul_mem x.mem n, mul_pos (weight_pos n) x.pos⟩

@[simp] theorem times_val (n : ℕ+) (x : H.Positive) :
    (x.times n).val = weight n * x.val := rfl

/-- Divide x and y by the numerator and denominator of x/y. Bézout
ensures that the common predecessor still belongs to the subgroup. -/
theorem common (x y : H.Positive) :
    ∃ (z : H.Positive) (m n : ℕ+), z.times m = x ∧ z.times n = y := by
  let r := x.val / y.val
  let z := y.val / (r.den : ℚ)
  have hd : (0 : ℚ) < r.den := Nat.cast_pos.mpr r.den_pos
  have hx : (r.num : ℚ) * z = x.val := by
    change (r.num : ℚ) * (y.val / (r.den : ℚ)) = _
    rw [← mul_div_assoc, ← div_mul_eq_mul_div, Rat.num_div_den]
    exact div_mul_cancel₀ _ y.pos.ne'
  have hy : (r.den : ℚ) * z = y.val := mul_div_cancel₀ _ hd.ne'
  have hz : z ∈ H.carrier := by
    obtain ⟨a, b, hab⟩ := r.isCoprime_num_den
    have he : a • x.val + b • y.val = z := by
      rw [zsmul_eq_mul, zsmul_eq_mul]
      have h : (a : ℚ) * r.num + (b : ℚ) * r.den = 1 := by exact_mod_cast hab
      calc
        _ = ((a : ℚ) * r.num + (b : ℚ) * r.den) * z := by
          rw [add_mul, mul_assoc, mul_assoc, hx, hy]
        _ = z := by rw [h, one_mul]
    rw [← he]
    exact H.carrier.add_mem (H.carrier.zsmul_mem x.mem a) (H.carrier.zsmul_mem y.mem b)
  obtain ⟨m, hm⟩ := weight_of_pos (Rat.num_pos.mpr (show 0 < r from div_pos x.pos y.pos))
  refine ⟨⟨z, hz, div_pos y.pos hd⟩, m, ⟨r.den, r.den_pos⟩, ext ?_, ext hy⟩
  change weight m * z = _
  rw [hm]
  exact hx

end Positive

instance : Nonempty H.Positive := by
  obtain ⟨x, hx⟩ := (exists_zero_lt : ∃ x : H.carrier, 0 < x)
  exact ⟨⟨x, x.property, hx⟩⟩

/-- The positive cone functor, with n acting by multiplication by n. -/
def cone : Base ⥤ Type where
  obj _ := H.Positive
  map n := ↾(Positive.times n)
  map_id _ := by
    ext x
    change weight 1 * x.val = x.val
    rw [weight_one, one_mul]
  map_comp m n := by
    ext x
    change ℕ+ at n m
    change weight (n * m) * x.val = weight n * (weight m * x.val)
    rw [weight_mul, mul_assoc]

theorem cone_flat : Flat H.cone where
  inhabited := inferInstanceAs (Nonempty H.Positive)
  common := Positive.common
  free x m n e := by
    change H.Positive at x
    exact weight_injective (mul_right_cancel₀ x.pos.ne' (congrArg Positive.val e))

def point : SitePoint := ofFlat H.cone H.cone_flat

end RankGroup
end ArithmeticTensor.ArithmeticSite
