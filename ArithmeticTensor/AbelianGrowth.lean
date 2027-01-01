module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Polynomial growth of finite products in a commutative group

A word of length n in a finite alphabet in a commutative monoid depends
only on the multiplicities of its letters. This polynomial bound disappears
in the comparison of C⋆-norms by repeated squaring.
-/

@[expose] public section

open Filter
open scoped Pointwise Topology

namespace ArithmeticTensor.Crossed

section Products

variable {G : Type*} [CommMonoid G] [DecidableEq G]

private theorem card_two_pow (g : G) (n : ℕ) :
    (({g, 1} : Finset G) ^ n).card ≤ n + 1 := by
  have sub : ({g, 1} : Finset G) ^ n ⊆ (Finset.range (n + 1)).image (g ^ ·) := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨0, by simp, pow_zero g⟩)
    | succ n ih =>
      rw [pow_succ]
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_mul.mp hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (ih hy)
      rw [Finset.mem_range] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (Nat.succ_lt_succ hk), pow_succ _ k⟩
      · exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt hk), (mul_one _).symm⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (Finset.card_range _))

private theorem card_insert_one_pow (s : Finset G) (n : ℕ) :
    ((insert 1 s) ^ n).card ≤ (n + 1) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [Finset.singleton_pow]
  | @insert g s hg ih =>
    have sub : insert (1 : G) (insert g s) ⊆ ({g, 1} : Finset G) * insert 1 s := by
      intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | h
      · exact Finset.mem_mul.mpr ⟨1, by simp, 1, by simp, one_mul _⟩
      · exact Finset.mem_mul.mpr ⟨x, by simp, 1, by simp, mul_one _⟩
      · exact Finset.mem_mul.mpr ⟨1, by simp, x, Finset.mem_insert_of_mem h, one_mul _⟩
    apply (Finset.card_le_card (Finset.pow_subset_pow_left sub)).trans
    rw [mul_pow, Finset.card_insert_of_notMem hg, pow_succ']
    exact Finset.card_mul_le.trans (Nat.mul_le_mul (card_two_pow _ _) ih)

/-- At most (n + 1)^|s| group elements occur as products of n letters from s. -/
theorem card_products_le (s : Finset G) (n : ℕ) : (s ^ n).card ≤ (n + 1) ^ s.card :=
  (Finset.card_le_card (Finset.pow_subset_pow_left (Finset.subset_insert 1 s))).trans
    (card_insert_one_pow s n)

end Products

/-- A polynomial loss in a bound on every dyadic power has no effect on the base. -/
theorem le_of_dyadic_bound {x y : ℝ} (hy : 0 ≤ y) (d : ℕ)
    (h : ∀ k : ℕ, x ^ (2 ^ k) ≤ (((2 ^ k : ℕ) : ℝ) + 1) ^ d * y ^ (2 ^ k)) :
    x ≤ y := by
  by_contra! hxy
  have hx := hy.trans_lt hxy
  have hr := tendsto_pow_const_mul_const_pow_of_lt_one d (div_nonneg hy hx.le)
    ((div_lt_one hx).mpr hxy)
  have ht := (hr.const_mul ((2 : ℝ) ^ d)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℕ) from one_lt_two))
  rw [mul_zero] at ht
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const zero_lt_one).exists
  let n := 2 ^ k
  have h₁ : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n from Nat.one_le_pow _ _ (by decide))
  have h₂ : 1 ≤ ((n : ℝ) + 1) ^ d * (y / x) ^ n := by
    rw [div_pow, ← mul_div_assoc, one_le_div (pow_pos hx _)]
    exact h k
  apply (not_lt_of_ge h₂)
  calc
    _ ≤ (2 * (n : ℝ)) ^ d * (y / x) ^ n := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (div_nonneg hy hx.le) _)
      rw [two_mul]
      exact pow_le_pow_left₀ (by positivity) (add_le_add_right h₁ _) _
    _ < 1 := by rw [mul_pow, mul_assoc]; exact hk

end ArithmeticTensor.Crossed
