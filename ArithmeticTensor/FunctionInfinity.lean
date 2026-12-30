module

public import ArithmeticTensor.FunctionPoles
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Data.Int.WithZero

/-!
# Places above infinity

A nontrivial absolute value extends across an algebraic extension by
embedding in an algebraic closure of the completion and pulling back the
spectral norm. Apply this to the degree valuation on F(X). Thus the
places above infinity are included and form a nonempty finite set.
-/

@[expose] public section

open scoped NNReal WithZero
noncomputable section

namespace ArithmeticTensor.FunctionAdeles

variable {K : Type*} [Field K]

theorem norm_diagonal (w : AbsoluteValue K ℝ) (k : K) :
    ‖algebraMap K w.Completion k‖ = w k := by
  rw [AbsoluteValue.Completion.algebraMap_def, AbsoluteValue.Completion.norm_coe]
  rfl

variable (F : Type*) [Field F] [Finite F]

include F in
theorem ultrametric_completion [Algebra F K] (w : AbsoluteValue K ℝ) :
    IsUltrametricDist w.Completion := by
  let := ultrametric F w
  apply isUltrametricDist_iff_forall_norm_natCast_le_one.mpr
  intro n
  rw [← map_natCast (algebraMap K w.Completion), norm_diagonal]
  have h := IsUltrametricDist.norm_natCast_le_one (WithAbs w) n
  change w (WithAbs.equiv w n) ≤ 1 at h
  rwa [map_natCast (WithAbs.equiv w)] at h

include F in
theorem extend_absoluteValue [Algebra F K] (w : AbsoluteValue K ℝ) (hw : w.IsNontrivial)
    (L : Type*) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    ∃ u : AbsoluteValue L ℝ, ∀ k : K, u (algebraMap K L k) = w k := by
  obtain ⟨x, hx⟩ := hw.exists_abv_gt_one
  let : NontriviallyNormedField w.Completion :=
    { (inferInstance : NormedField w.Completion) with
      non_trivial := ⟨algebraMap K w.Completion x, by rwa [norm_diagonal]⟩ }
  have := ultrametric_completion F w
  let E := AlgebraicClosure w.Completion
  let : Algebra K E := Algebra.compHom E (algebraMap K w.Completion)
  let i : L →ₐ[K] E := IsAlgClosed.lift
  let : NormedField E := spectralNorm.normedField w.Completion E
  refine ⟨(NormedField.toAbsoluteValue E).comp (f := i.toRingHom) i.injective, fun k => ?_⟩
  change spectralNorm w.Completion E (i (algebraMap K L k)) = _
  rw [i.commutes]
  exact (spectralNorm_extends (L := E) (algebraMap K w.Completion k)).trans (norm_diagonal w k)

open WithZeroMulInt

/-- A real normalization of the degree valuation. Its equivalence class
is independent of the chosen base greater than one. -/
def degreeAbs [DecidableEq (RatFunc F)] {b : ℝ≥0} (hb : 1 < b) :
    AbsoluteValue (RatFunc F) ℝ where
  toFun x := toNNReal hb.ne_zero (RatFunc.inftyValuation F x)
  map_mul' x y := by rw [map_mul, map_mul, NNReal.coe_mul]
  nonneg' _ := NNReal.zero_le_coe
  eq_zero' _ := by simp
  add_le' x y := by
    have h := (toNNReal_strictMono hb).monotone
    have he := h ((RatFunc.inftyValuation F).map_add x y)
    rw [h.map_max] at he
    exact (NNReal.coe_le_coe.mpr he).trans (by
      rw [NNReal.coe_max]
      exact max_le_add_of_nonneg (NNReal.zero_le_coe) (NNReal.zero_le_coe))

omit [Finite F] in
theorem degreeAbs_equiv [DecidableEq (RatFunc F)] {b c : ℝ≥0} (hb : 1 < b) (hc : 1 < c) :
    (degreeAbs F hb).IsEquiv (degreeAbs F hc) := fun _ _ =>
  (toNNReal_strictMono hb).le_iff_le.trans (toNNReal_strictMono hc).le_iff_le.symm

omit [Finite F] in
theorem degreeAbs_X [DecidableEq (RatFunc F)] {b : ℝ≥0} (hb : 1 < b) :
    1 < degreeAbs F hb RatFunc.X := by
  change 1 < toNNReal hb.ne_zero (RatFunc.inftyValuation F RatFunc.X)
  rw [RatFunc.inftyValuation.X]
  exact (map_one (toNNReal hb.ne_zero)).ge.trans_lt
    ((toNNReal_strictMono hb) (WithZero.one_lt_exp_iff.mpr one_pos))

variable (K : Type*) [Field K] [Algebra (RatFunc F) K] [FunctionField F K]

/-- All places over the pole of the chosen rational parameter. -/
def infinity : Set (Place K) := poles (algebraMap (RatFunc F) K RatFunc.X)

theorem infinity_nonempty : (infinity F K).Nonempty := by
  classical
  let hb : (1 : ℝ≥0) < 2 := one_lt_two
  let w := degreeAbs F hb
  have hw : w.IsNontrivial := ⟨RatFunc.X, RatFunc.X_ne_zero, (degreeAbs_X F hb).ne'⟩
  obtain ⟨u, hu⟩ := extend_absoluteValue F w hw K
  have hx : 1 < u (algebraMap (RatFunc F) K RatFunc.X) := by
    rw [hu]
    exact degreeAbs_X F hb
  have h : u.IsNontrivial := ⟨_, u.pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩
  exact ⟨Place.ofAbs u h, (Place.abv_ofAbs u h).one_lt_iff.mpr hx⟩

theorem infinity_finite [Algebra F K] [IsScalarTower F (RatFunc F) K] :
    (infinity F K).Finite :=
  finite_poles F _

end ArithmeticTensor.FunctionAdeles
