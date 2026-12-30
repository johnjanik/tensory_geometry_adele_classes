module

public import ArithmeticTensor.ScalingOutgoing
public import Mathlib.Tactic.Ring

/-!
# Left and right germs at 1

Read a germ on the two rays t ↦ 1 - t and t ↦ 1 + t near zero.
They jointly determine it. For an affine function the left ray
reverses the sign of the slope.
-/

@[expose] public section

open Filter Topology
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite

namespace AtOne

open LexScalar

def restrict (u : Ray → Ray) (h : Tendsto u (𝓝 0) (𝓝 1)) : AtOne →+* AtZero where
  toFun g := g.compTendsto u h
  map_zero' := rfl
  map_one' := rfl
  map_add' f g := Germ.inductionOn₂ f g (fun _ _ => rfl)
  map_mul' f g := Germ.inductionOn₂ f g (fun _ _ => rfl)

def left : AtOne →+* AtZero :=
  restrict (fun t => 1 - t) (by
    have h : Continuous (fun t : Ray => 1 - t) := continuous_const.sub continuous_id
    simpa using h.tendsto 0)

def right : AtOne →+* AtZero :=
  restrict (fun t => 1 + t) (by
    have h : Continuous (fun t : Ray => 1 + t) := continuous_const.add continuous_id
    simpa using h.tendsto 0)

theorem ext_sides {u v : AtOne} (hl : left u = left v) (hr : right u = right v) : u = v := by
  induction u, v using Germ.inductionOn₂ with
  | h f g =>
    have he : (fun t => f (1 - t)) =ᶠ[𝓝 (0 : Ray)] (fun t => g (1 - t)) := Germ.coe_eq.mp hl
    have hk : (fun t => f (1 + t)) =ᶠ[𝓝 (0 : Ray)] (fun t => g (1 + t)) := Germ.coe_eq.mp hr
    have h₁ : Tendsto (fun t : Ray => 1 - t) (𝓝 1) (𝓝 0) := by
      have hc : Continuous (fun t : Ray => 1 - t) := continuous_const.sub continuous_id
      simpa using hc.tendsto 1
    have h₂ : Tendsto (fun t : Ray => t - 1) (𝓝 1) (𝓝 0) := by
      have hc : Continuous (fun t : Ray => t - 1) := continuous_id.sub continuous_const
      simpa using hc.tendsto 1
    apply Germ.coe_eq.mpr
    filter_upwards [he.comp_tendsto h₁, hk.comp_tendsto h₂] with t ht ht'
    rcases le_total t 1 with h | h
    · simpa only [Function.comp_apply, tsub_tsub_cancel_of_le h] using ht
    · simpa only [Function.comp_apply, add_tsub_cancel_of_le h] using ht'

theorem left_line (a b : ℝ) :
    left (↑(line a b) : AtOne) = outgoing (finite (a + b) (-b)) := by
  change (↑(fun t : Ray => line a b (1 - t)) : AtZero) = ↑(line (a + b) (-b))
  apply Germ.coe_eq.mpr
  filter_upwards [eventually_lt_nhds (show (0 : Ray) < 1 from zero_lt_one)] with t ht
  rw [line, line, NNReal.coe_sub ht.le, NNReal.coe_one]
  ring_nf

theorem right_line (a b : ℝ) :
    right (↑(line a b) : AtOne) = outgoing (finite (a + b) b) := by
  change (↑(fun t : Ray => line a b (1 + t)) : AtZero) = ↑(line (a + b) b)
  apply Germ.coe_eq.mpr
  filter_upwards with t
  simp only [line, NNReal.coe_add, NNReal.coe_one]
  ring_nf

/-- The two affine pieces meet at value a. -/
def corner (a l r : ℝ) : AtOne :=
  (↑(line (a - l) l) : AtOne) + (↑(line (a - r) r) : AtOne)

theorem left_corner (a : ℝ) {l r : ℝ} (h : l ≤ r) :
    left (corner a l r) = outgoing (finite a (-l)) := by
  rw [corner, map_add, left_line, left_line, sub_add_cancel, sub_add_cancel, ← map_add,
    add_same, max_eq_left (neg_le_neg h)]

theorem right_corner (a : ℝ) {l r : ℝ} (h : l ≤ r) :
    right (corner a l r) = outgoing (finite a r) := by
  rw [corner, map_add, right_line, right_line, sub_add_cancel, sub_add_cancel, ← map_add,
    add_same, max_eq_right h]

theorem corner_value (a l r : ℝ) : (corner a l r).value = MaxTropical.trop (a : WithBot ℝ) := by
  change max (line (a - l) l 1) (line (a - r) r 1) = _
  simp [line]

theorem corner_ne_zero (a l r : ℝ) : corner a l r ≠ 0 := by
  intro h
  have he : MaxTropical.trop (a : WithBot ℝ) = 0 :=
    (corner_value a l r).symm.trans (congrArg Germ.value h)
  exact WithBot.coe_ne_bot (MaxTropical.trop_injective he)

variable {a b l r m n : ℝ}

theorem corner_unique (h : l ≤ r) (k : m ≤ n) (e : corner a l r = corner b m n) :
    a = b ∧ l = m ∧ r = n := by
  have hl := congrArg left e
  have hr := congrArg right e
  rw [left_corner a h, left_corner b k, outgoing_finite, outgoing_finite, Germ.coe_eq] at hl
  rw [right_corner a h, right_corner b k, outgoing_finite, outgoing_finite, Germ.coe_eq] at hr
  obtain ⟨hab, hlm⟩ := line_unique hl
  exact ⟨hab, neg_injective hlm, (line_unique hr).2⟩

theorem corner_add_lt (h : l ≤ r) (k : m ≤ n) (hab : a < b) :
    corner a l r + corner b m n = corner b m n := by
  apply ext_sides
  · rw [map_add, left_corner a h, left_corner b k, ← map_add, add_of_lt hab]
  · rw [map_add, right_corner a h, right_corner b k, ← map_add, add_of_lt hab]

/-- With equal values the outer two slopes survive the maximum. -/
theorem corner_add_same (a : ℝ) (h : l ≤ r) (k : m ≤ n) :
    corner a l r + corner a m n = corner a (min l m) (max r n) := by
  have hs : min l m ≤ max r n := (min_le_left _ _).trans (h.trans (le_max_left _ _))
  apply ext_sides
  · rw [map_add, left_corner a h, left_corner a k, left_corner a hs, ← map_add,
      add_same, max_neg_neg]
  · rw [map_add, right_corner a h, right_corner a k, right_corner a hs, ← map_add, add_same]

theorem corner_mul (a b : ℝ) (h : l ≤ r) (k : m ≤ n) :
    corner a l r * corner b m n = corner (a + b) (l + m) (r + n) := by
  apply ext_sides
  · rw [map_mul, left_corner a h, left_corner b k, left_corner _ (add_le_add h k),
      ← map_mul, mul_finite, neg_add]
  · rw [map_mul, right_corner a h, right_corner b k, right_corner _ (add_le_add h k),
      ← map_mul, mul_finite]

theorem corner_line (a b : ℝ) : corner (a + b) b b = (↑(line a b) : AtOne) := by
  rw [corner, add_sub_cancel_right]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun t => max_self (line a b t)

end AtOne
end ArithmeticTensor.ScalingSite
