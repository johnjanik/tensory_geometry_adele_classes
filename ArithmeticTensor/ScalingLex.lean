module

public import ArithmeticTensor.ArithmeticScalars
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# The max-plus extension of the lexicographic group ℝ × H

The first coordinate is the value. When the values agree, tropical
addition takes the larger outgoing slope. Multiplication adds both
coordinates. The extra bottom element is the tropical zero.
-/

@[expose] public section

open MaxTropical
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite

abbrev LexScalar (G : Type) := MaxPlus (ℝ ×ₗ G)

namespace LexScalar

open ArithmeticSite (maxCases maxMap)

variable {G K : Type}

def finite (a : ℝ) (b : G) : LexScalar G :=
  trop ((toLex (a, b) : ℝ ×ₗ G) : WithBot (ℝ ×ₗ G))

theorem cases (x : LexScalar G) : x = 0 ∨ ∃ (a : ℝ) (b : G), x = finite a b := by
  rcases maxCases x with h | ⟨v, hv⟩
  · exact Or.inl h
  · exact Or.inr ⟨(ofLex v).1, (ofLex v).2, hv⟩

theorem finite_le [LinearOrder G] {a c : ℝ} {b d : G} :
    finite a b ≤ finite c d ↔ a < c ∨ a = c ∧ b ≤ d := by
  change ((toLex (a, b) : ℝ ×ₗ G) : WithBot (ℝ ×ₗ G)) ≤ ↑(toLex (c, d)) ↔ _
  rw [WithBot.coe_le_coe, Prod.Lex.le_iff]
  rfl

theorem add_of_lt [LinearOrder G] {a c : ℝ} (h : a < c) (b d : G) :
    finite a b + finite c d = finite c d :=
  max_eq_right (show finite a b ≤ finite c d from finite_le.mpr (Or.inl h))

theorem add_same [LinearOrder G] (a : ℝ) (b d : G) :
    finite a b + finite a d = finite a (max b d) := by
  rcases le_total b d with h | h
  · rw [max_eq_right h]
    exact max_eq_right (finite_le.mpr (Or.inr ⟨rfl, h⟩))
  · rw [max_eq_left h]
    exact max_eq_left (finite_le.mpr (Or.inr ⟨rfl, h⟩))

theorem mul_finite [AddCommGroup G] (a c : ℝ) (b d : G) :
    finite a b * finite c d = finite (a + c) (b + d) := rfl

/-- Projection on values, sending minus infinity to minus infinity. -/
def project (G : Type) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] :
    LexScalar G →+* TropicalReal :=
  maxMap (AddMonoidHom.mk' (fun p : ℝ ×ₗ G => (ofLex p).1) (fun _ _ => rfl))
    (fun _ _ h => (Prod.Lex.le_iff.mp h).elim (fun h => h.le) (fun h => h.1.le))

theorem project_finite [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (a : ℝ) (b : G) :
    project G (finite a b) = trop (a : WithBot ℝ) := rfl

variable [AddCommGroup G] [LinearOrder G] [AddCommGroup K] [LinearOrder K]

def onSlope (f : G →+ K) : (ℝ ×ₗ G) →+ (ℝ ×ₗ K) :=
  AddMonoidHom.mk' (fun p => toLex ((ofLex p).1, f (ofLex p).2)) (by
    intro p q
    apply ofLex.injective
    exact Prod.ext rfl (map_add f _ _))

theorem onSlope_strict {f : G →+ K} (hf : StrictMono f) : StrictMono (onSlope f) := by
  intro p q h
  apply Prod.Lex.lt_iff.mpr
  rcases Prod.Lex.lt_iff.mp h with h | ⟨he, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨he, hf h⟩

variable [IsOrderedAddMonoid G] [IsOrderedAddMonoid K]

def mapSlope (f : G →+ K) (hf : StrictMono f) : LexScalar G →+* LexScalar K :=
  maxMap (onSlope f) (onSlope_strict hf).monotone

theorem mapSlope_finite (f : G →+ K) (hf : StrictMono f) (a : ℝ) (b : G) :
    mapSlope f hf (finite a b) = finite a (f b) := rfl

theorem mapSlope_injective (f : G →+ K) (hf : StrictMono f) :
    Function.Injective (mapSlope f hf) :=
  trop_injective.comp ((WithBot.map_injective (onSlope_strict hf).injective).comp untrop_injective)

theorem project_mapSlope (f : G →+ K) (hf : StrictMono f) (x : LexScalar G) :
    project K (mapSlope f hf x) = project G x := by
  rcases cases x with rfl | ⟨a, b, rfl⟩
  · simp only [map_zero]
  · rfl

end LexScalar
end ArithmeticTensor.ScalingSite
