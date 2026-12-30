module

public import Mathlib.NumberTheory.FunctionField
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.RingTheory.Valuation.IsTrivialOn

/-!
# Places of a global function field

Index by all nontrivial real absolute values modulo equivalence. In
particular there is no choice of an affine chart in the indexing set.
Over a finite field each absolute value is trivial on the constants and
is nonarchimedean. A representative supplies the corresponding valuation.
-/

@[expose] public section

open scoped NNReal
noncomputable section

namespace ArithmeticTensor.FunctionAdeles

variable (K : Type*) [Field K]

def placeRel : Setoid {w : AbsoluteValue K ℝ // w.IsNontrivial} where
  r a b := a.val.IsEquiv b.val
  iseqv := ⟨fun _ => .rfl, fun h => h.symm, fun h k => h.trans k⟩

def Place := Quotient (placeRel K)

namespace Place

variable {K}

def ofAbs (w : AbsoluteValue K ℝ) (hw : w.IsNontrivial) : Place K :=
  Quotient.mk (placeRel K) ⟨w, hw⟩

def representative (v : Place K) : {w : AbsoluteValue K ℝ // w.IsNontrivial} :=
  Quotient.out (s := placeRel K) v

abbrev abv (v : Place K) := v.representative.val

theorem nontrivial (v : Place K) : v.abv.IsNontrivial := v.representative.property

theorem ofAbs_abv (v : Place K) : ofAbs v.abv v.nontrivial = v :=
  Quotient.out_eq (s := placeRel K) v

theorem ofAbs_eq_iff {w u : AbsoluteValue K ℝ} {hw : w.IsNontrivial} {hu : u.IsNontrivial} :
    ofAbs w hw = ofAbs u hu ↔ w.IsEquiv u := Quotient.eq

theorem abv_ofAbs (w : AbsoluteValue K ℝ) (hw : w.IsNontrivial) :
    (ofAbs w hw).abv.IsEquiv w :=
  ofAbs_eq_iff.mp (ofAbs_abv _)

theorem eq_iff (v w : Place K) : v = w ↔ v.abv.IsEquiv w.abv := by
  rw [← ofAbs_eq_iff (hw := v.nontrivial) (hu := w.nontrivial), ofAbs_abv, ofAbs_abv]

end Place

variable {K} (F : Type*) [Field F] [Finite F] [Algebra F K]

theorem constant_abv (w : AbsoluteValue K ℝ) {a : F} (ha : a ≠ 0) :
    w (algebraMap F K a) = 1 := by
  obtain ⟨n, hn, h⟩ := (isOfFinOrder_of_finite (Units.mk0 a ha)).exists_pow_eq_one
  have e : a ^ n = 1 := by simpa using congrArg Units.val h
  apply (pow_eq_one_iff_of_nonneg (w.nonneg _) hn.ne').mp
  rw [← map_pow, ← map_pow, e, map_one, map_one]

include F

/-- An absolute value on any extension of a finite field is ultrametric. -/
theorem ultrametric (w : AbsoluteValue K ℝ) : IsUltrametricDist (WithAbs w) := by
  apply isUltrametricDist_iff_forall_norm_natCast_le_one.mpr
  intro n
  have e : ‖(n : WithAbs w)‖ = w (algebraMap F K (n : F)) := by
    change w (WithAbs.equiv w n) = _
    rw [map_natCast (WithAbs.equiv w), map_natCast (algebraMap F K)]
  rw [e]
  by_cases h : (n : F) = 0
  · rw [h, map_zero, map_zero]; exact zero_le_one
  · exact (constant_abv F w h).le

namespace Place

variable (v : Place K)

theorem nonarchimedean : IsNonarchimedean v.abv := by
  let := ultrametric F v.abv
  intro x y
  exact IsUltrametricDist.norm_add_le_max (WithAbs.toAbs v.abv x) (WithAbs.toAbs v.abv y)

def valuation : Valuation K ℝ≥0 where
  toFun x := ⟨v.abv x, v.abv.nonneg _⟩
  map_zero' := NNReal.eq (map_zero _)
  map_one' := NNReal.eq (map_one _)
  map_mul' x y := NNReal.eq (map_mul _ x y)
  map_add_le_max' x y := v.nonarchimedean F x y

theorem valuation_coe (x : K) : (v.valuation F x : ℝ) = v.abv x := rfl

instance : (v.valuation F).IsTrivialOn F where
  eq_one _ ha := NNReal.eq (constant_abv F v.abv ha)

theorem pole_iff (x : K) : 1 < v.valuation F x ↔ 1 < v.abv x := Iff.rfl

theorem pole_transcendental {x : K} (hx : 1 < v.abv x) : Transcendental F x :=
  Valuation.transcendental_of_ne_one F x
    (v.abv.pos_iff.mp (zero_lt_one.trans hx)) ((v.pole_iff F x).mpr hx).ne'

end Place
end ArithmeticTensor.FunctionAdeles
