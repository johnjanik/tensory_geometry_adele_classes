module

public import ArithmeticTensor.ScalingEmbeddedStalk
public import ArithmeticTensor.ScalingSides

/-!
# Normal form for an embedded scalar stalk

A finite germ is uniquely specified by its value at 1 and its two
one-sided slopes in H, in increasing order. They can be equal.
The remaining germ is the empty maximum.
-/

@[expose] public section

open Filter MaxTropical
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite

@[ext] structure SlopeData (H : AddSubgroup ℝ) where
  value : ℝ
  left : ℝ
  right : ℝ
  left_mem : left ∈ H
  right_mem : right ∈ H
  ordered : left ≤ right

namespace SlopeData

open AtOne

variable {H : AddSubgroup ℝ}

def germ (p : SlopeData H) : slopeGerms H :=
  ⟨corner p.value p.left p.right, _,
    (SlopeChart.affine (p.value - p.left) _ p.left_mem).sup
      (SlopeChart.affine (p.value - p.right) _ p.right_mem), rfl⟩

theorem value_germ (p : SlopeData H) :
    atOne H p.germ = trop (p.value : WithBot ℝ) :=
  corner_value p.value p.left p.right

theorem germ_injective : Function.Injective (germ (H := H)) := by
  intro p q e
  obtain ⟨h₁, h₂, h₃⟩ := corner_unique p.ordered q.ordered
    (show corner p.value p.left p.right = corner q.value q.left q.right from congrArg Subtype.val e)
  exact SlopeData.ext h₁ h₂ h₃

theorem germ_ne_zero (p : SlopeData H) : p.germ ≠ 0 :=
  fun h => corner_ne_zero p.value p.left p.right (congrArg Subtype.val h)

theorem corners_add (p q : SlopeData H) : ∃ s : SlopeData H, s.germ = p.germ + q.germ := by
  rcases lt_trichotomy p.value q.value with h | h | h
  · exact ⟨q, Subtype.ext (corner_add_lt p.ordered q.ordered h).symm⟩
  · have hl : min p.left q.left ∈ H := by
      rcases min_choice p.left q.left with he | he
      · rw [he]; exact p.left_mem
      · rw [he]; exact q.left_mem
    have hr : max p.right q.right ∈ H := by
      rcases max_choice p.right q.right with he | he
      · rw [he]; exact p.right_mem
      · rw [he]; exact q.right_mem
    have hs : min p.left q.left ≤ max p.right q.right :=
      (min_le_left _ _).trans (p.ordered.trans (le_max_left _ _))
    refine ⟨⟨p.value, _, _, hl, hr, hs⟩, Subtype.ext ?_⟩
    change corner p.value _ _ = corner p.value p.left p.right + corner q.value q.left q.right
    rw [← h, corner_add_same p.value p.ordered q.ordered]
  · rw [add_comm]
    exact ⟨p, Subtype.ext (corner_add_lt q.ordered p.ordered h).symm⟩

theorem normal_form (u : slopeGerms H) : u = 0 ∨ ∃! p : SlopeData H, p.germ = u := by
  suffices u = 0 ∨ ∃ p : SlopeData H, p.germ = u by
    rcases this with h | ⟨p, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, rfl, fun _ h => germ_injective h⟩
  obtain ⟨_, f, hf, rfl⟩ := u
  suffices (f : AtOne) = 0 ∨ ∃ p : SlopeData H, p.germ.val = (f : AtOne) by
    rcases this with h | ⟨p, hp⟩
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr ⟨p, Subtype.ext hp⟩
  induction hf with
  | zero => exact Or.inl rfl
  | affine a b hb =>
    exact Or.inr ⟨⟨a + b, b, b, hb, hb, le_rfl⟩, corner_line a b⟩
  | sup _ _ hf hg =>
    rw [Germ.coe_add]
    rcases hf with h | ⟨p, hp⟩
    · rw [h, zero_add]; exact hg
    rcases hg with h | ⟨q, hq⟩
    · rw [h, add_zero]; exact Or.inr ⟨p, hp⟩
    obtain ⟨s, hs⟩ := corners_add p q
    rw [← hp, ← hq]
    exact Or.inr ⟨s, congrArg Subtype.val hs⟩

def toGerm : WithBot (SlopeData H) → slopeGerms H := WithBot.recBotCoe 0 germ

theorem toGerm_bijective : Function.Bijective (toGerm (H := H)) := by
  constructor
  · intro x y h
    cases x using WithBot.recBotCoe <;> cases y using WithBot.recBotCoe
    · rfl
    · exact (germ_ne_zero _ h.symm).elim
    · exact (germ_ne_zero _ h).elim
    · exact congrArg WithBot.some (germ_injective h)
  · intro u
    rcases normal_form u with rfl | ⟨p, rfl, -⟩
    · exact ⟨⊥, rfl⟩
    · exact ⟨↑p, rfl⟩

def equiv (H : AddSubgroup ℝ) : WithBot (SlopeData H) ≃ slopeGerms H :=
  Equiv.ofBijective _ toGerm_bijective

end SlopeData

namespace Embedded

variable (S : Embedded)

/-- Coordinates of an embedded stalk element, including minus infinity. -/
def slopeEquiv : S.model.stalk scalars.obj ≃ WithBot (SlopeData S.val) :=
  S.stalkEquiv.toEquiv.trans (SlopeData.equiv S.val).symm

theorem character_slopes (s : S.model.stalk scalars.obj) :
    S.model.character s = trop (WithBot.map SlopeData.value (S.slopeEquiv s)) := by
  rw [← S.atOne_stalkEquiv]
  have he : SlopeData.toGerm (S.slopeEquiv s) = S.stalkEquiv s :=
    (SlopeData.equiv S.val).apply_symm_apply _
  rw [← he]
  cases S.slopeEquiv s using WithBot.recBotCoe with
  | bot => exact map_zero (atOne S.val)
  | coe p => exact SlopeData.value_germ p

end Embedded
end ArithmeticTensor.ScalingSite
