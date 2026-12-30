module

public import ArithmeticTensor.ScalingPresentation
public import ArithmeticTensor.ArithmeticStalk

/-!
# Convex piecewise affine germs with slopes in a real subgroup

Use Mathlib's neighborhood germs at 1. A germ belongs to the subsemiring
if it has a representative which is a finite maximum of affine functions
with slopes in the prescribed subgroup. The empty maximum is minus infinity.
-/

@[expose] public section

open Filter Topology MaxTropical
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite

abbrev AtOne := Germ (𝓝 (1 : Ray)) TropicalReal

def line (a b : ℝ) (t : Ray) : TropicalReal :=
  trop ((a + b * (t : ℝ) : ℝ) : WithBot ℝ)

theorem line_mul (a b c d : ℝ) : line a b * line c d = line (a + c) (b + d) := by
  funext t
  rw [Pi.mul_apply, line, line, line, ← trop_add, ← WithBot.coe_add,
    add_mul, add_add_add_comm]

theorem affine_scale (a : ℝ) (k : ℤ) (r : Ray) :
    (fun t => affine a k (r * t)) = line a (k * (r : ℝ)) := by
  funext t
  rw [affine, line, NNReal.coe_mul, mul_assoc]

inductive SlopeChart (H : AddSubgroup ℝ) : (Ray → TropicalReal) → Prop
  | zero : SlopeChart H 0
  | affine (a b : ℝ) : b ∈ H → SlopeChart H (line a b)
  | sup {f g} : SlopeChart H f → SlopeChart H g → SlopeChart H (f + g)

namespace SlopeChart

variable {H : AddSubgroup ℝ} {f g : Ray → TropicalReal}

theorem one : SlopeChart H 1 := by
  have h : line 0 0 = 1 := by
    funext t
    simp only [line, zero_mul, zero_add]
    rfl
  rw [← h]
  exact affine _ _ H.zero_mem

theorem affine_mul (a b : ℝ) (hb : b ∈ H) (hg : SlopeChart H g) :
    SlopeChart H (line a b * g) := by
  induction hg with
  | zero => rw [mul_zero]; exact zero
  | affine c d hd => rw [line_mul]; exact affine _ _ (H.add_mem hb hd)
  | sup _ _ hu hv => rw [mul_add]; exact sup hu hv

theorem mul (hf : SlopeChart H f) (hg : SlopeChart H g) : SlopeChart H (f * g) := by
  induction hf with
  | zero => rw [zero_mul]; exact zero
  | affine a b hb => exact affine_mul a b hb hg
  | sup _ _ hu hv => rw [add_mul]; exact sup hu hv

theorem of_chart (hf : Chart f) {r : Ray} (hr : (r : ℝ) ∈ H) :
    SlopeChart H (fun t => f (r * t)) := by
  induction hf with
  | zero => exact zero
  | line a k =>
    rw [affine_scale]
    exact affine _ _ (by rw [← zsmul_eq_mul]; exact H.zsmul_mem hr k)
  | sup _ _ hu hv => exact sup hu hv

theorem mono {K : AddSubgroup ℝ} (h : H ≤ K) (hf : SlopeChart H f) :
    SlopeChart K f := by
  induction hf with
  | zero => exact zero
  | affine a b hb => exact affine a b (h hb)
  | sup _ _ hu hv => exact sup hu hv

end SlopeChart

/-- A subsemiring of the actual germs, independent of any choice of
presentation of a point or generators of the subgroup. -/
def slopeGerms (H : AddSubgroup ℝ) : Subsemiring AtOne where
  carrier := {u | ∃ f : Ray → TropicalReal, SlopeChart H f ∧ (f : AtOne) = u}
  zero_mem' := ⟨0, SlopeChart.zero, rfl⟩
  one_mem' := ⟨1, SlopeChart.one, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.sup hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩

theorem slopeGerms_mono {H K : AddSubgroup ℝ} (h : H ≤ K) :
    slopeGerms H ≤ slopeGerms K := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, hf.mono h, rfl⟩

def atOne (H : AddSubgroup ℝ) : slopeGerms H →+* TropicalReal :=
  Germ.valueRingHom.comp (slopeGerms H).subtype

namespace Embedded

variable (S : Embedded)

theorem place_mem (x : S.model.H.Positive) : (S.model.place x : ℝ) ∈ S.val :=
  (S.coordinates.symm x.elem).property

theorem place_pos (x : S.model.H.Positive) : 0 < S.model.place x := by
  change (0 : ℝ) < S.model.value x.elem
  rw [← map_zero S.model.value]
  exact S.strict x.elem_pos

theorem scale_times (x : S.model.H.Positive) (n : ℕ+) (t : Ray) :
    S.model.place (x.times n) * t = dil n (S.model.place x * t) := by
  rw [Model.place_times, dil, dil, mul_assoc]

/-- A finite family of slopes in a rank-one group has a common positive
unit. In these units the entire maximum has integral slopes. -/
theorem integral_chart {g : Ray → TropicalReal} (hg : SlopeChart S.val g) :
    ∃ (x : S.model.H.Positive) (f : charts), (fun t => f.val (S.model.place x * t)) = g := by
  induction hg with
  | zero =>
    obtain ⟨x⟩ := (inferInstance : Nonempty S.model.H.Positive)
    exact ⟨x, 0, rfl⟩
  | affine a b hb =>
    have hr : b ∈ S.model.value.range := by rw [S.range_eq]; exact hb
    obtain ⟨v, rfl⟩ := hr
    obtain ⟨x, k, rfl⟩ := S.model.H.signed_positive v
    refine ⟨x, ⟨affine a k, Chart.line a k⟩, ?_⟩
    rw [map_zsmul, zsmul_eq_mul]
    exact affine_scale a k (S.model.place x)
  | sup _ _ hf hg =>
    obtain ⟨x, f, rfl⟩ := hf
    obtain ⟨y, g, rfl⟩ := hg
    obtain ⟨z, m, n, rfl, rfl⟩ := x.common y
    refine ⟨z, rescale m f + rescale n g, ?_⟩
    funext t
    rw [Pi.add_apply, scale_times, scale_times]
    rfl

end Embedded
end ArithmeticTensor.ScalingSite
