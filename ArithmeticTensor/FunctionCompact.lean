module

public import ArithmeticTensor.FunctionAdeleRing
public import ArithmeticTensor.CompactUnitBall

/-!
# Compact local rings in a global function field

At a place v choose x with |x| > 1. The constant term at infinity
approximates each integral element of F(x) to radius |x|⁻¹. A family
independent over F modulo this smaller ball is linearly independent
over F(x), so it has bounded size. This gives a finite cover even for
inseparable extensions.
-/

@[expose] public section

open Polynomial IntermediateField Metric
open scoped NNReal RestrictedProduct
noncomputable section

namespace ArithmeticTensor.FunctionAdeles

variable (F : Type*) [Field F] [Finite F] {K : Type*} [Field K] [Algebra F K]

namespace Place

variable {v : Place K} {x : K}

omit [Finite F] in
private theorem cancel_leading (p q : F[X]) (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p.natDegree ≤ q.natDegree) : ∃ c : F, (p - C c * q).degree < q.degree := by
  rcases h.eq_or_lt with h|h
  · let c := p.leadingCoeff / q.leadingCoeff
    have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq)
    have he : p.degree = q.degree := by rw [degree_eq_natDegree hp, degree_eq_natDegree hq, h]
    refine ⟨c, ?_⟩
    refine (degree_sub_lt_left (q := C c * q) (by rwa [degree_C_mul hc]) hp ?_).trans_eq he
    rw [leadingCoeff_mul, leadingCoeff_C]
    exact (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hq)).symm
  · exact ⟨0, by simpa using (natDegree_lt_natDegree_iff hp).mp h⟩

/-- Approximation by constants in the rational subfield. -/
theorem constant_approx (hx : v ∈ poles x) (a : F⟮x⟯) (ha : v.valuation F a.val ≤ 1) :
    ∃ c : F, v.valuation F (a.val - algebraMap F K c) ≤ v.valuation F x⁻¹ := by
  obtain ⟨p, q, he⟩ := (mem_adjoin_simple_iff F a.val).mp a.property
  rw [he] at ha ⊢
  by_cases hp : p = 0
  · exact ⟨0, by simp [hp]⟩
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  obtain ⟨c, hc⟩ := cancel_leading F p q hp hq ((at_pole_le_one F hx p q hp hq).mp ha)
  have hd : aeval x q ≠ 0 := fun h =>
    hq (transcendental_iff.mp (v.pole_transcendental F (x := x) hx) q h)
  refine ⟨c, ?_⟩
  rw [div_sub' hd, mul_comm (aeval x q), ← aeval_C (R := F) x c, ← map_mul, ← map_sub]
  let r := p - C c * q
  by_cases hr : r = 0
  · change v.valuation F (aeval x r / _) ≤ _
    simp [hr]
  have ht : (X * r).natDegree ≤ q.natDegree := by
    rw [natDegree_X_mul hr]
    exact natDegree_lt_natDegree hr hc
  have hb := (at_pole_le_one F hx (X * r) q (mul_ne_zero X_ne_zero hr) hq).mpr ht
  rw [map_mul, aeval_X, mul_div_assoc, map_mul] at hb
  have hx' : 0 < v.valuation F x := zero_lt_one.trans ((v.pole_iff F _).mpr hx)
  rw [map_inv₀, ← mul_le_mul_iff_right₀ hx', mul_inv_cancel₀ hx'.ne']
  exact hb

/-- Independence over the constants modulo the ball of radius |x|⁻¹. -/
private def Separated (v : Place K) (x : K) {n : ℕ} (b : Fin n → K) : Prop :=
  ∀ c : Fin n → F, v.valuation F (∑ j, algebraMap F K (c j) * b j) ≤ v.valuation F x⁻¹ →
    ∀ j, c j = 0

private theorem independent (hx : v ∈ poles x) {n : ℕ} (b : Fin n → K)
    (hb : ∀ j, v.valuation F (b j) ≤ 1) (hs : Separated F v x b) :
    LinearIndependent F⟮x⟯ b := by
  let V := v.valuation F
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  obtain ⟨m, _, hmax⟩ := Finset.univ.exists_max_image
    (fun j => V (g j).val) ⟨i, Finset.mem_univ i⟩
  have hi' : (g i).val ≠ 0 := fun e => hi (Subtype.ext e)
  have hp := (V.pos_iff.mpr hi').trans_le (hmax i (Finset.mem_univ _))
  let d (j) : F⟮x⟯ := g j / g m
  have hd (j) : V (d j).val ≤ 1 := by
    change V ((g j).val / (g m).val) ≤ 1
    rw [map_div₀, div_le_one₀ hp]
    exact hmax j (Finset.mem_univ _)
  choose c hc using fun j => constant_approx F hx (d j) (hd j)
  have hz : ∑ j, (d j).val * b j = 0 := by
    change (∑ j, (g j).val / (g m).val * b j) = 0
    simp only [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    change (∑ j, g j • b j) * _ = 0
    rw [hg, zero_mul]
  have hsum : V (∑ j, algebraMap F K (c j) * b j) ≤ V x⁻¹ := by
    rw [← sub_zero (∑ j, algebraMap F K (c j) * b j), ← hz, ← Finset.sum_sub_distrib]
    apply V.map_sum_le
    intro j _
    rw [← sub_mul, map_mul, Valuation.map_sub_swap]
    exact (mul_le_of_le_one_right zero_le (hb j)).trans (hc j)
  have hcm := hc m
  have hdm : (d m).val = 1 := div_self (V.pos_iff.mp hp)
  rw [hdm, hs c hsum m, map_zero, sub_zero, map_one, map_inv₀] at hcm
  exact (inv_lt_one_of_one_lt₀ ((v.pole_iff F _).mpr hx)).not_ge hcm

/-- A finite cover at the radius supplied by the pole. -/
theorem finite_approx (hx : v ∈ poles x) [FiniteDimensional F⟮x⟯ K] :
    ∃ D : Set K, D.Finite ∧ ∀ a : K, v.valuation F a ≤ 1 →
      ∃ d ∈ D, v.valuation F (a - d) ≤ v.valuation F x⁻¹ := by
  classical
  by_contra h
  push Not at h
  have aux (n : ℕ) : ∃ b : Fin n → K,
      (∀ i, v.valuation F (b i) ≤ 1) ∧ Separated F v x b := by
    induction n with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨b, hb, hs⟩ := ih
      let z (c : Fin n → F) : K := ∑ i, algebraMap F K (c i) * b i
      obtain ⟨a, ha, hfar⟩ := h (Set.range z) (Set.finite_range z)
      refine ⟨Fin.cons a b, Fin.cases ha (fun i => hb i), ?_⟩
      intro c hc
      rw [Fin.sum_univ_succ] at hc
      simp only [Fin.cons_zero, Fin.cons_succ] at hc
      let t (i : Fin n) := c i.succ
      change v.valuation F (algebraMap F K (c 0) * a + z t) ≤ _ at hc
      by_cases h0 : c 0 = 0
      · rw [h0, map_zero, zero_mul, zero_add] at hc
        exact Fin.cases h0 (hs t hc)
      · exfalso
        let w (i : Fin n) := -(c 0)⁻¹ * t i
        apply (hfar (z w) ⟨w, rfl⟩).not_ge
        have hz : z w = -(algebraMap F K (c 0))⁻¹ * z t := by
          simp only [z, w, map_mul, map_neg, map_inv₀, Finset.mul_sum, mul_assoc]
        have he : a - z w =
            (algebraMap F K (c 0))⁻¹ * (algebraMap F K (c 0) * a + z t) := by
          rw [hz, neg_mul, sub_neg_eq_add, mul_add, ← mul_assoc,
            inv_mul_cancel₀ ((_root_.map_ne_zero (algebraMap F K)).mpr h0), one_mul]
        rw [he, map_mul, map_inv₀, Valuation.IsTrivialOn.eq_one _ h0, inv_one, one_mul]
        exact hc
  obtain ⟨b, hb, hs⟩ := aux (Module.finrank F⟮x⟯ K + 1)
  have hdim := (independent F hx b hb hs).fintype_card_le_finrank
  rw [Fintype.card_fin] at hdim
  exact (Nat.not_succ_le_self _) hdim

variable [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

theorem compact_integers (v : Place K) : IsCompact (v.integers F : Set v.Completion) := by
  have := ultrametric_completion F v.abv
  obtain ⟨x, hx⟩ := v.nontrivial.exists_abv_gt_one
  have := FunctionField.finiteDimensional_of_adjoin_transcendental (v.pole_transcendental F hx)
  obtain ⟨D, hD, ha⟩ := finite_approx F (x := x) (v := v) hx
  have he : (v.integers F : Set v.Completion) = closedBall 0 1 := by
    ext y
    rw [mem_closedBall, dist_zero_right]
    exact Iff.rfl
  rw [he]
  have hd : DenseRange (algebraMap K v.Completion) := by
    intro z
    apply closure_mono _ (AbsoluteValue.Completion.denseRange_coe v.abv z)
    rintro _ ⟨a, rfl⟩
    refine ⟨WithAbs.equiv v.abv a, ?_⟩
    rw [AbsoluteValue.Completion.algebraMap_def]
    rfl
  apply compact_unit_ball _ hd x⁻¹ _ _ D hD
  · intro a ha'
    rw [norm_diagonal] at ha'
    obtain ⟨d, hd', h⟩ := ha a ha'
    refine ⟨d, hd', ?_⟩
    rw [norm_diagonal, norm_diagonal]
    exact h
  · rw [norm_diagonal, map_inv₀]
    exact inv_pos.mpr (zero_lt_one.trans hx)
  · rw [norm_diagonal, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hx

end Place

variable (K) [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

theorem adeleLocallyCompact : LocallyCompactSpace (AdeleRing F K) := by
  have : ∀ w : Place K, LocallyCompactSpace w.Completion :=
    fun w => (w.compact_integers F).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((w.isOpen_integers F).mem_nhds (w.integers F).zero_mem)
  have : Fact (∀ w : Place K, IsOpen (w.integers F : Set w.Completion)) :=
    ⟨fun w => w.isOpen_integers F⟩
  exact RestrictedProduct.locallyCompactSpace_of_addGroup (B := fun w : Place K => w.integers F)
    (fun w : Place K => w.Completion) (Filter.Eventually.of_forall (Place.compact_integers F))

end ArithmeticTensor.FunctionAdeles
