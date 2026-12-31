module

public import ArithmeticTensor.CompactUnitBall
public import ArithmeticTensor.Adele
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing

/-!
# Local compactness for number field adèles

A finite system of representatives modulo a prime ideal provides a
finite cover of the integral ball in the local completion. Use all
finite places in the restricted product and all archimedean factors.
-/

@[expose] public section

open IsDedekindDomain NumberField Metric
open scoped NumberField.AdeleRing RestrictedProduct WithZero
noncomputable section

namespace ArithmeticTensor

private theorem discrete_bound {z : ℤᵐ⁰} (hz : z < 1) : z ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h : z = 0
  · exact h ▸ zero_le
  rw [← WithZero.log_le_iff_le_exp h]
  have hn : WithZero.log z < (0 : ℤ) :=
    (WithZero.log_lt_iff_lt_exp h).mpr (by rwa [WithZero.exp_zero])
  omega

variable (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem compact_adic_integers :
    IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  classical
  let i := algebraMap K (v.adicCompletion K)
  let V := v.valuation K
  have hv (z : K) : Valued.v (i z) = V z := by
    exact v.valuedAdicCompletion_eq_valuation' z
  have he : (v.adicCompletionIntegers K : Set (v.adicCompletion K)) = closedBall 0 1 := by
    ext z
    rw [mem_closedBall, dist_zero_right, Valued.toNormedField.norm_le_one_iff]
    exact Iff.rfl
  rw [he]
  obtain ⟨q, hq⟩ := v.valuation_exists_uniformizer K
  have hp : 0 < ‖i q‖ := norm_pos_iff.mpr ((map_ne_zero i).mpr
    (V.ne_zero_iff.mp (by rw [show V q = _ from hq]; exact WithZero.exp_ne_zero)))
  have hq' : ‖i q‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff, hv, show V q = _ from hq,
      WithZero.exp_lt_one_iff]
    exact neg_one_lt_zero
  have := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let r := Function.surjInv (Ideal.Quotient.mk_surjective (I := v.asIdeal))
  let d := fun t => algebraMap (𝓞 K) K (r t)
  apply compact_unit_ball i (v.denseRange_algebraMap K) q hp hq' (Set.range d)
    (Set.finite_range d)
  intro x hx
  rw [Valued.toNormedField.norm_le_one_iff, hv] at hx
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hx 1
  let t := Ideal.Quotient.mk v.asIdeal a
  have ht : r t - a ∈ v.asIdeal :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (Function.surjInv_eq _ t)
  have h₁ : V (d t - algebraMap (𝓞 K) K a) < 1 := by
    unfold d V
    rw [← map_sub]
    exact (v.valuation_lt_one_iff_mem (K := K) _).mpr ht
  refine ⟨d t, ⟨t, rfl⟩, ?_⟩
  rw [Valued.toNormedField.norm_le_iff, hv, hv, show V q = _ from hq, Valuation.map_sub_swap,
    ← sub_add_sub_cancel (d t) (algebraMap (𝓞 K) K a) x]
  exact (V.map_add _ _).trans (max_le (discrete_bound h₁) (discrete_bound ha))

theorem adeleLocallyCompact : LocallyCompactSpace 𝔸[K] := by
  have : ∀ w : HeightOneSpectrum (𝓞 K), LocallyCompactSpace (w.adicCompletion K) :=
    fun w => (compact_adic_integers K w).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((Valued.isOpen_valuationSubring _).mem_nhds (w.adicCompletionIntegers K).zero_mem)
  have : Fact (∀ w : HeightOneSpectrum (𝓞 K),
      IsOpen (w.adicCompletionIntegers K : Set (w.adicCompletion K))) :=
    ⟨fun _ => Valued.isOpen_valuationSubring _⟩
  have : LocallyCompactSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) :=
    RestrictedProduct.locallyCompactSpace_of_addGroup (B := fun w => w.adicCompletionIntegers K)
      (fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K)
      (Filter.Eventually.of_forall (compact_adic_integers K))
  exact inferInstanceAs <| LocallyCompactSpace (NumberField.InfiniteAdeleRing K ×
    IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)

end ArithmeticTensor
