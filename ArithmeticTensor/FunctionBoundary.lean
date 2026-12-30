module

public import ArithmeticTensor.FunctionReconstruction
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# A nonunit test for reconstruction

The adèle which is one at every finite place and zero above infinity
is nonzero and noninvertible. Both assertions use actual places of K.
-/

@[expose] public section

open scoped NNReal
noncomputable section

namespace ArithmeticTensor.FunctionAdeles

open ESheaf

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra (RatFunc F) K]
  [FunctionField F K]

/-- Extend the X-adic absolute value to get a place away from infinity. -/
theorem exists_finite_place : ∃ v : Place K, v ∉ infinity F K := by
  let hb : (1 : ℝ≥0) < 2 := one_lt_two
  let w := (Polynomial.idealX F).adicAbv (K := RatFunc F) hb
  have hw : w RatFunc.X < 1 := by
    apply ((Polynomial.idealX F).adicAbv_lt_one_iff hb _).mpr
    rw [Polynomial.valuation_X_eq_neg_one, WithZero.exp_lt_one_iff]
    exact neg_one_lt_zero
  have hw' : w.IsNontrivial := ⟨RatFunc.X, RatFunc.X_ne_zero, hw.ne⟩
  obtain ⟨u, hu⟩ := extend_absoluteValue F w hw' K
  have hx : u (algebraMap (RatFunc F) K RatFunc.X) < 1 := by rwa [hu]
  have h : u.IsNontrivial :=
    ⟨_, (map_ne_zero (algebraMap (RatFunc F) K)).mpr RatFunc.X_ne_zero, hx.ne⟩
  exact ⟨Place.ofAbs u h, ((Place.abv_ofAbs u h).lt_one_iff.mpr hx).not_gt⟩

variable [Algebra F K]

def finitePart : AdeleRing F K := by
  classical
  exact ⟨fun v => if v ∈ infinity F K then 0 else 1, Filter.Eventually.of_forall fun v => by
    change (if v ∈ infinity F K then (0 : v.Completion) else 1) ∈ v.integers F
    split
    · exact (v.integers F).zero_mem
    · exact (v.integers F).one_mem⟩

omit [FunctionField F K] in
theorem finitePart_apply (v : Place K) [Decidable (v ∈ infinity F K)] :
    finitePart F K v = if v ∈ infinity F K then 0 else 1 := by
  simp [finitePart, DFunLike.coe]

theorem finitePart_ne_zero : finitePart F K ≠ 0 := by
  classical
  obtain ⟨v, hv⟩ := exists_finite_place F K
  intro h
  have he := congrArg (AdeleRing.coord F v) h
  rw [map_zero] at he
  change finitePart F K v = 0 at he
  rw [finitePart_apply, ite_eq_right hv] at he
  exact one_ne_zero he

theorem finitePart_not_isUnit : ¬IsUnit (finitePart F K) := by
  classical
  obtain ⟨v, hv⟩ := infinity_nonempty F K
  intro h
  apply (h.map (AdeleRing.coord F v)).ne_zero
  change finitePart F K v = 0
  rw [finitePart_apply, ite_eq_left hv]

variable [IsScalarTower F (RatFunc F) K]

theorem finitePart_aut :
    Subsingleton (TensorIso (adeleScalars F K) (finitePart F K) (finitePart F K)) :=
  adeleAutSubsingleton (finitePart_ne_zero F K)

theorem finitePart_not_origin :
    IsEmpty (TensorIso (adeleScalars F K) 0 (finitePart F K)) := by
  constructor
  intro η
  obtain ⟨k, h⟩ := adeleReconstruction 0 (finitePart F K) η
  exact finitePart_ne_zero F K (h.symm.trans (smul_zero k))

end ArithmeticTensor.FunctionAdeles
