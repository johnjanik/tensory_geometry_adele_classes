module

public import ArithmeticTensor.ScalingSite
public import ArithmeticTensor.Tropical
public import Mathlib.Algebra.Ring.Subsemiring.Basic

/-!
# Local integral-slope functions on the Scaling Site

Use the local description of convex piecewise affine functions as finite
maxima of affine functions. Slopes are integers, intercepts are real,
and the empty maximum is tropical zero. Pullback by n multiplies slopes
by n. Membership in the semiring of sections is local on the open.
-/

@[expose] public section

open CategoryTheory MaxTropical
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite

def affine (a : ℝ) (k : ℤ) (t : Ray) : TropicalReal :=
  trop ((a + k * (t : ℝ) : ℝ) : WithBot ℝ)

/-- Finite maxima, including the empty maximum. -/
inductive Chart : (Ray → TropicalReal) → Prop
  | zero : Chart 0
  | line (a : ℝ) (k : ℤ) : Chart (affine a k)
  | sup {f g} : Chart f → Chart g → Chart (f + g)

namespace Chart

variable {f g : Ray → TropicalReal}

theorem one : Chart 1 := by
  have h : affine 0 0 = 1 := by
    funext t
    simp only [affine, Int.cast_zero, zero_mul, zero_add]
    rfl
  rw [← h]
  exact line _ _

theorem line_mul (a : ℝ) (k : ℤ) (hg : Chart g) : Chart (affine a k * g) := by
  induction hg with
  | zero => rw [mul_zero]; exact zero
  | line b j =>
    have he : affine a k * affine b j = affine (a + b) (k + j) := by
      funext t
      rw [Pi.mul_apply, affine, affine, affine, ← trop_add, ← WithBot.coe_add,
        Int.cast_add, add_mul, add_add_add_comm]
    rw [he]
    exact line _ _
  | sup _ _ hf hg => rw [mul_add]; exact sup hf hg

theorem mul (hf : Chart f) (hg : Chart g) : Chart (f * g) := by
  induction hf with
  | zero => rw [zero_mul]; exact zero
  | line a k => exact line_mul a k hg
  | sup _ _ hu hv => rw [add_mul]; exact sup hu hv

theorem pull (hf : Chart f) (n : ℕ+) : Chart (f ∘ dil n) := by
  induction hf with
  | zero => exact zero
  | line a k =>
    have he : affine a k ∘ dil n = affine a (k * (n : ℕ)) := by
      funext t
      simp only [Function.comp_apply, affine, dil, NNReal.coe_mul, NNReal.coe_natCast,
        Int.cast_mul, Int.cast_natCast, mul_assoc]
    rw [he]
    exact line _ _
  | sup _ _ hu hv => exact sup hu hv

end Chart

def functions (U : Domain) : Subsemiring (U.opens → TropicalReal) where
  carrier := {s | ∀ x : U.opens, ∃ (V : Domain) (g : Ray → TropicalReal),
    x.val ∈ V.opens ∧ Chart g ∧ ∀ y : U.opens, y.val ∈ V.opens → s y = g y.val}
  zero_mem' := fun _ => ⟨whole, 0, trivial, Chart.zero, fun _ _ => rfl⟩
  one_mem' := fun _ => ⟨whole, 1, trivial, Chart.one, fun _ _ => rfl⟩
  add_mem' {s t} hs ht x := by
    obtain ⟨V, f, hv, hf, h⟩ := hs x
    obtain ⟨W, g, hw, hg, k⟩ := ht x
    exact ⟨meet V W, f + g, ⟨hv, hw⟩, hf.sup hg,
      fun y hy => congrArg₂ (· + ·) (h y hy.1) (k y hy.2)⟩
  mul_mem' {s t} hs ht x := by
    obtain ⟨V, f, hv, hf, h⟩ := hs x
    obtain ⟨W, g, hw, hg, k⟩ := ht x
    exact ⟨meet V W, f * g, ⟨hv, hw⟩, hf.mul hg,
      fun y hy => congrArg₂ (· * ·) (h y hy.1) (k y hy.2)⟩

variable {U V : Domain}

def Hom.act (f : U ⟶ V) (x : U.opens) : V.opens :=
  ⟨dil f.n x.val, f.maps _ x.property⟩

def pull (f : U ⟶ V) : functions V →+* functions U where
  toFun s := ⟨fun x => s.val (f.act x), by
    intro x
    obtain ⟨W, g, hw, hg, h⟩ := s.property (f.act x)
    exact ⟨pre f.n W, g ∘ dil f.n, hw, hg.pull f.n, fun y hy => h _ hy⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem pull_apply (f : U ⟶ V) (s : functions V) (x : U.opens) :
    (pull f s).val x = s.val (f.act x) := rfl

def presheaf : Domainᵒᵖ ⥤ Type where
  obj U := functions U.unop
  map f := ↾(pull f.unop)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    funext x
    exact congrArg s.val (Subtype.ext (dil_one x.val))
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    funext x
    exact congrArg s.val (Subtype.ext (dil_mul f.unop.n g.unop.n x.val))

end ArithmeticTensor.ScalingSite
