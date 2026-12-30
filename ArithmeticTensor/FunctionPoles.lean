module

public import ArithmeticTensor.FunctionPlaces

/-!
# A rational function has only finitely many poles

For the poles of x, the restrictions to F(x) all give the same order
on absolute values. Weak approximation separates a finite family of
these places by elements that are linearly independent over F(x).
Their number is therefore bounded by [K : F(x)], also in inseparable
extensions. This is the finiteness needed by the diagonal adèle.
-/

@[expose] public section

open IntermediateField Polynomial
open scoped NNReal
noncomputable section

namespace ArithmeticTensor.FunctionAdeles

variable {K : Type*} [Field K] (F : Type*) [Field F] [Finite F] [Algebra F K]

def poles (x : K) : Set (Place K) := {v | 1 < v.abv x}

namespace Place

variable {x : K} {v w : Place K}

/-- A quotient of nonzero polynomials has value at most one at a pole
of x precisely when the numerator has no larger degree. -/
theorem at_pole_le_one (hv : v ∈ poles x) (p q : F[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    v.valuation F (aeval x p / aeval x q) ≤ 1 ↔ p.natDegree ≤ q.natDegree := by
  have hx := (v.pole_iff F x).mpr hv
  rw [map_div₀, valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hx hp,
    valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hx hq,
    div_le_one₀ (pow_pos (zero_lt_one.trans hx) _), pow_le_pow_iff_right₀ hx]

theorem same_bound (hv : v ∈ poles x) (hw : w ∈ poles x) (z : F⟮x⟯) :
    v.valuation F z.val ≤ 1 ↔ w.valuation F z.val ≤ 1 := by
  obtain ⟨p, q, e⟩ := (mem_adjoin_simple_iff F z.val).mp z.property
  rw [e]
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  rw [at_pole_le_one F hv p q hp hq, at_pole_le_one F hw p q hp hq]

theorem same_order (hv : v ∈ poles x) (hw : w ∈ poles x) (a b : F⟮x⟯) :
    v.valuation F a.val ≤ v.valuation F b.val ↔
      w.valuation F a.val ≤ w.valuation F b.val := by
  by_cases hb : b.val = 0
  · simp [hb]
  have h := same_bound F hv hw (a / b)
  change v.valuation F (a.val / b.val) ≤ 1 ↔ w.valuation F (a.val / b.val) ≤ 1 at h
  rwa [map_div₀, map_div₀, div_le_one₀ ((v.valuation F).pos_iff.mpr hb),
    div_le_one₀ ((w.valuation F).pos_iff.mpr hb)] at h

end Place

/-- Coefficients of a dependence would have a common largest index for
all the places. At its own place the corresponding term strictly dominates. -/
private theorem independent {ι : Type*} [Fintype ι] {x : K} (v : ι → Place K)
    (h : ∀ i, v i ∈ poles x) (b : ι → K)
    (hb : ∀ i, 1 < (v i).abv (b i) ∧ ∀ j ≠ i, (v j).abv (b i) < 1) :
    LinearIndependent F⟮x⟯ b := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  let V := fun j => (v j).valuation F
  obtain ⟨m, hm, hmax⟩ := Finset.univ.exists_max_image
    (fun j => V i (g j).val) ⟨i, Finset.mem_univ i⟩
  have largest (j : ι) : V m (g j).val ≤ V m (g m).val :=
    (Place.same_order F (h i) (h m) _ _).mp (hmax j (Finset.mem_univ _))
  have hi' : (g i).val ≠ 0 := fun e => hi (Subtype.ext e)
  have hp := ((V m).pos_iff.mpr hi').trans_le (largest i)
  have big : V m (g m).val < V m (g m • b m) := by
    change _ < V m ((g m).val * b m)
    rw [map_mul]
    exact lt_mul_of_one_lt_right hp ((v m).pole_iff F _ |>.mpr (hb m).1)
  have e : V m (∑ j, g j • b j) = V m (g m • b m) := by
    apply Valuation.map_sum_eq_of_lt _ hm
    intro j hj
    have hne : m ≠ j := fun e => (Finset.mem_sdiff.mp hj).2 (Finset.mem_singleton.mpr e.symm)
    have small : V m (b j) < 1 := (hb j).2 m hne
    change V m ((g j).val * b j) < _
    rw [map_mul]
    exact ((mul_le_of_le_one_right zero_le small.le).trans (largest j)).trans_lt big
  rw [hg, map_zero] at e
  exact (hp.trans big).ne e

/-- A finite family of distinct poles is bounded in size by the field degree. -/
theorem pole_bound {x : K} [FiniteDimensional F⟮x⟯ K] (s : Finset (Place K))
    (hs : (s : Set (Place K)) ⊆ poles x) : s.card ≤ Module.finrank F⟮x⟯ K := by
  let v : s → Place K := Subtype.val
  have hne : Pairwise fun i j => ¬(v i).abv.IsEquiv (v j).abv :=
    fun _ _ h e => h (Subtype.ext ((Place.eq_iff _ _).mpr e))
  choose b hb using AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv
    (v := fun i => (v i).abv) (fun i => (v i).nontrivial) hne
  simpa only [Fintype.card_coe] using
    (independent F v (fun i => hs i.property) b hb).fintype_card_le_finrank

variable [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

include F in
theorem finite_poles (x : K) : (poles x).Finite := by
  by_contra hinf
  obtain ⟨v, hv⟩ := Set.Infinite.nonempty hinf
  have htr := v.pole_transcendental F (x := x) hv
  have := FunctionField.finiteDimensional_of_adjoin_transcendental htr
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank F⟮x⟯ K + 1)
  exact (Nat.not_succ_le_self _) (hcard ▸ pole_bound F s hs)

end ArithmeticTensor.FunctionAdeles
