module

public import ArithmeticTensor.ScalingOutgoing

/-!
# Value and outgoing integer slope of a chart at zero

A finite maximum reduces near zero to one of its affine terms, with
the largest slope breaking a tie in the constant term. The outgoing
germ embedding makes the resulting two coordinates unique.
-/

@[expose] public section

open Filter Topology MaxTropical
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite

def chartLine (a : ℝ) (k : ℤ) : charts := ⟨affine a k, Chart.line a k⟩

theorem chartLine_rescale (n : ℕ+) (a : ℝ) (k : ℤ) :
    rescale n (chartLine a k) = chartLine a (k * (n : ℕ)) := by
  apply Subtype.ext
  funext t
  change affine a k (dil n t) = affine a (k * (n : ℕ)) t
  simp only [affine, dil, NNReal.coe_mul, NNReal.coe_natCast,
    Int.cast_mul, Int.cast_natCast, mul_assoc]

@[elab_as_elim]
theorem charts_induction {P : charts → Prop} (g : charts) (zero : P 0)
    (line : ∀ a k, P (chartLine a k)) (sup : ∀ f g, P f → P g → P (f + g)) : P g := by
  obtain ⟨g, hg⟩ := g
  change Chart g at hg
  induction hg with
  | zero => exact zero
  | line a k => exact line a k
  | sup hf hg ihf ihg => exact sup ⟨_, hf⟩ ⟨_, hg⟩ ihf ihg

namespace LexScalar

def integralOutgoing : LexScalar ℤ →+* AtZero :=
  outgoing.comp (mapSlope (Int.castAddHom ℝ) Int.cast_strictMono)

theorem integralOutgoing_injective : Function.Injective integralOutgoing :=
  outgoing_injective.comp (mapSlope_injective _ Int.cast_strictMono)

theorem integralOutgoing_finite (a : ℝ) (k : ℤ) :
    integralOutgoing (finite a k) = (↑(affine a k) : AtZero) := rfl

theorem exists_initial (g : charts) : ∃ v, integralOutgoing v = (g.val : AtZero) := by
  induction g using charts_induction with
  | zero => exact ⟨0, map_zero _⟩
  | line a k => exact ⟨finite a k, rfl⟩
  | sup f g hf hg =>
    obtain ⟨v, hv⟩ := hf
    obtain ⟨w, hw⟩ := hg
    exact ⟨v + w, (map_add _ _ _).trans (congrArg₂ (· + ·) hv hw)⟩

def initial : charts →+* LexScalar ℤ where
  toFun g := (exists_initial g).choose
  map_zero' := integralOutgoing_injective
    ((exists_initial 0).choose_spec.trans (map_zero _).symm)
  map_one' := integralOutgoing_injective
    ((exists_initial 1).choose_spec.trans (map_one _).symm)
  map_add' f g := by
    apply integralOutgoing_injective
    rw [(exists_initial (f + g)).choose_spec, map_add,
      (exists_initial f).choose_spec, (exists_initial g).choose_spec]
    rfl
  map_mul' f g := by
    apply integralOutgoing_injective
    rw [(exists_initial (f * g)).choose_spec, map_mul,
      (exists_initial f).choose_spec, (exists_initial g).choose_spec]
    rfl

theorem integralOutgoing_initial (g : charts) :
    integralOutgoing (initial g) = (g.val : AtZero) := (exists_initial g).choose_spec

theorem initial_eq_iff (f g : charts) :
    initial f = initial g ↔ f.val =ᶠ[𝓝 (0 : Ray)] g.val := by
  rw [← integralOutgoing_injective.eq_iff, integralOutgoing_initial,
    integralOutgoing_initial, Germ.coe_eq]

theorem initial_line (a : ℝ) (k : ℤ) :
    initial (chartLine a k) = finite a k :=
  integralOutgoing_injective (integralOutgoing_initial _)

theorem initial_finite_iff (g : charts) (a : ℝ) (k : ℤ) :
    initial g = finite a k ↔ g.val =ᶠ[𝓝 (0 : Ray)] affine a k := by
  rw [← initial_line, initial_eq_iff]
  rfl

theorem project_initial (g : charts) : project ℤ (initial g) = g.val 0 := by
  rw [← project_mapSlope (Int.castAddHom ℝ) Int.cast_strictMono, ← outgoing_value]
  exact congrArg Germ.value (integralOutgoing_initial g)

end LexScalar
end ArithmeticTensor.ScalingSite
