module

public import ArithmeticTensor.ScalingLex
public import ArithmeticTensor.ScalingSlopes

/-!
# One-sided affine germs

The germ of a + bt at the left endpoint of the ray determines both
coefficients. Comparison of affine functions sufficiently close to the
endpoint is lexicographic, so these germs realize the lexicographic
max-plus semiring. The integral subsemiring contains the germ of every
integral chart.
-/

@[expose] public section

open Filter Topology MaxTropical
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite

abbrev AtZero := Germ (𝓝 (0 : Ray)) TropicalReal

namespace LexScalar

theorem line_zero (a b : ℝ) : line a b 0 = trop (a : WithBot ℝ) := by
  simp [line]

theorem line_le_near {a b c d : ℝ} (h : finite a b ≤ finite c d) :
    ∀ᶠ t in 𝓝 (0 : Ray), line a b t ≤ line c d t := by
  rcases finite_le.mp h with hac | ⟨heq, hbd⟩
  · have hf : Continuous (fun t : Ray => a + b * (t : ℝ)) :=
      continuous_const.add (continuous_const.mul NNReal.continuous_coe)
    have hg : Continuous (fun t : Ray => c + d * (t : ℝ)) :=
      continuous_const.add (continuous_const.mul NNReal.continuous_coe)
    have he : ∀ᶠ t : Ray in 𝓝 (0 : Ray), a + b * (t : ℝ) < c + d * (t : ℝ) :=
      (isOpen_lt hf hg).mem_nhds (x := (0 : Ray)) (by simpa using hac)
    exact he.mono fun _ ht => WithBot.coe_le_coe.mpr ht.le
  · subst c
    exact Eventually.of_forall fun t => WithBot.coe_le_coe.mpr
      (add_le_add_right (mul_le_mul_of_nonneg_right hbd t.val_nonneg) _)

theorem line_unique {a b c d : ℝ} (h : line a b =ᶠ[𝓝 (0 : Ray)] line c d) :
    a = c ∧ b = d := by
  have e := h.eq_of_nhds
  rw [line_zero, line_zero] at e
  obtain rfl := WithBot.coe_injective (trop_injective e)
  have hn : ∀ᶠ t in 𝓝[>] (0 : Ray), line a b t = line a d t :=
    h.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, hp⟩ := nonempty_of_mem (inter_mem hn self_mem_nhdsWithin)
  have he : a + b * (t : ℝ) = a + d * (t : ℝ) := WithBot.coe_injective (trop_injective ht)
  exact ⟨rfl, mul_right_cancel₀ (show (0 : ℝ) < t from hp).ne' (add_left_cancel he)⟩

def representative (x : LexScalar ℝ) : Ray → TropicalReal :=
  WithBot.recBotCoe 0 (fun p => line (ofLex p).1 (ofLex p).2) (untrop x)

theorem representative_add (x y : LexScalar ℝ) :
    representative (x + y) =ᶠ[𝓝 (0 : Ray)] representative x + representative y := by
  rcases cases x with rfl | ⟨a, b, rfl⟩
  · rw [zero_add, show representative 0 = 0 from rfl, zero_add]
  rcases cases y with rfl | ⟨c, d, rfl⟩
  · rw [add_zero, show representative 0 = 0 from rfl, add_zero]
  rcases le_total (finite a b) (finite c d) with h | h
  · rw [show finite a b + finite c d = finite c d from max_eq_right h]
    exact (line_le_near h).mono fun _ ht => (max_eq_right ht).symm
  · rw [show finite a b + finite c d = finite a b from max_eq_left h]
    exact (line_le_near h).mono fun _ ht => (max_eq_left ht).symm

theorem representative_mul (x y : LexScalar ℝ) :
    representative (x * y) = representative x * representative y := by
  rcases cases x with rfl | ⟨a, b, rfl⟩
  · rw [zero_mul, show representative 0 = 0 from rfl, zero_mul]
  rcases cases y with rfl | ⟨c, d, rfl⟩
  · rw [mul_zero, show representative 0 = 0 from rfl, mul_zero]
  exact (line_mul a b c d).symm

def outgoing : LexScalar ℝ →+* AtZero where
  toFun x := (representative x : AtZero)
  map_zero' := rfl
  map_one' := by
    have h : representative 1 = 1 := by
      change line 0 0 = 1
      funext t
      simp only [line, zero_mul, zero_add]
      rfl
    rw [h]
    rfl
  map_add' x y := Germ.coe_eq.mpr (representative_add x y)
  map_mul' x y := congrArg (fun g : Ray → TropicalReal => (g : AtZero)) (representative_mul x y)

theorem outgoing_finite (a b : ℝ) : outgoing (finite a b) = (↑(line a b) : AtZero) := rfl

theorem outgoing_value (x : LexScalar ℝ) : (outgoing x).value = project ℝ x := by
  rcases cases x with rfl | ⟨a, b, rfl⟩
  · rfl
  · exact line_zero a b

theorem outgoing_injective : Function.Injective outgoing := by
  intro x y h
  have he : project ℝ x = project ℝ y := by rw [← outgoing_value, ← outgoing_value, h]
  rcases cases x with rfl | ⟨a, b, rfl⟩ <;> rcases cases y with rfl | ⟨c, d, rfl⟩
  · rfl
  · exact (WithBot.coe_ne_bot (a := c) (trop_injective he.symm)).elim
  · exact (WithBot.coe_ne_bot (a := a) (trop_injective he)).elim
  · obtain ⟨rfl, rfl⟩ := line_unique (a := a) (b := b) (c := c) (d := d) (Germ.coe_eq.mp h)
    rfl

end LexScalar
end ArithmeticTensor.ScalingSite
