module

public import ArithmeticTensor.AdeleDenominators

/-!
# Every nonzero subgroup of the rationals comes from a finite adèle

Localize membership in an arbitrary additive subgroup using the ideal
of integer multipliers. At a prime the nonzero values have integer
exponents. A bounded set of exponents has a largest element, and an
unbounded set gives a zero coordinate.
-/

@[expose] public section

open NumberField IsDedekindDomain HeightOneSpectrum WithZero
noncomputable section

namespace ArithmeticTensor.RationalAdele

variable (H : AddSubgroup ℚ)

private theorem integer_mul {x : ℚ} (hx : x ∈ H) (r : 𝓞 ℚ) :
    algebraMap (𝓞 ℚ) ℚ r * x ∈ H := by
  rw [← Rat.ringOfIntegersEquiv_apply_coe, ← zsmul_eq_mul]
  exact H.zsmul_mem hx _

private def multipliers (x : ℚ) : Ideal (𝓞 ℚ) where
  carrier := {d | algebraMap (𝓞 ℚ) ℚ d * x ∈ H}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change algebraMap (𝓞 ℚ) ℚ (u + v) * x ∈ H
    rw [map_add, add_mul]
    exact H.add_mem hu hv
  smul_mem' u v hv := by
    change algebraMap (𝓞 ℚ) ℚ (u * v) * x ∈ H
    rw [map_mul, mul_assoc]
    exact integer_mul H hv u

/-- Local membership can be tested using a different witness in H at each prime. -/
theorem local_global (x : ℚ) :
    x ∈ H ↔ ∀ v : Prime, ∃ y ∈ H, v.valuation ℚ x ≤ v.valuation ℚ y := by
  refine ⟨fun hx _ => ⟨x, hx, le_rfl⟩, fun h => ?_⟩
  by_contra hx
  have ht : multipliers H x ≠ ⊤ := by
    apply (Ideal.ne_top_iff_one _).mpr
    change algebraMap (𝓞 ℚ) ℚ 1 * x ∉ H
    rwa [map_one, one_mul]
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ ht
  let v : Prime :=
    ⟨I, hI.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField ℚ)⟩
  obtain ⟨y, hy, hxy⟩ := h v
  have hpos := (v.valuation ℚ).pos_iff.mpr (show x ≠ 0 from fun e => hx (e ▸ H.zero_mem))
  have hy' := hpos.trans_le hxy
  have hint : v.valuation ℚ (x / y) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hy']
    exact hxy
  obtain ⟨n, d, he⟩ := v.exists_primeCompl_mul_eq_of_integer (x / y) hint
  apply d.property
  apply hle
  change algebraMap (𝓞 ℚ) ℚ d.val * x ∈ H
  rw [mul_comm, ← div_mul_cancel₀ x ((v.valuation ℚ).pos_iff.mp hy'), mul_right_comm, he]
  exact integer_mul H hy n

variable [Nontrivial H]

private theorem exists_nonzero : ∃ x ∈ H, x ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact ⟨x, x.property, fun e => hx (Subtype.ext e)⟩

/-- The local constraint on q is represented by multiplication by one element
of the completed field, possibly zero. -/
private theorem local_bound (v : Prime) :
    ∃ a : v.adicCompletion ℚ, ∀ q : ℚ,
      v.valuation ℚ q * Valued.v a ≤ 1 ↔ ∃ y ∈ H, v.valuation ℚ q ≤ v.valuation ℚ y := by
  let S := {n : ℤ | ∃ y ∈ H, v.valuation ℚ y = exp n}
  obtain ⟨x, hx, hx'⟩ := exists_nonzero H
  have hS : S.Nonempty :=
    ⟨_, x, hx, (exp_log ((v.valuation ℚ).ne_zero_iff.mpr hx')).symm⟩
  by_cases hb : BddAbove S
  · obtain ⟨n, ⟨y, hy, ey⟩, hn⟩ := hb.exists_isGreatest_of_nonempty hS
    obtain ⟨a, ha⟩ := v.valuedAdicCompletion_surjective ℚ (exp n)⁻¹
    refine ⟨a, fun q => ?_⟩
    rw [ha, mul_comm, inv_mul_le_one₀ exp_pos]
    constructor
    · intro h
      exact ⟨y, hy, ey.symm ▸ h⟩
    · rintro ⟨z, hz, he⟩
      apply he.trans
      by_cases ez : v.valuation ℚ z = 0
      · rw [ez]; exact zero_le
      rw [← exp_log ez, exp_le_exp]
      exact hn ⟨z, hz, (exp_log ez).symm⟩
  · refine ⟨0, fun q => iff_of_true (by rw [map_zero, mul_zero]; exact zero_le_one) ?_⟩
    by_cases eq : v.valuation ℚ q = 0
    · exact ⟨q, (v.valuation ℚ).zero_iff.mp eq ▸ H.zero_mem, le_rfl⟩
    obtain ⟨n, ⟨y, hy, ey⟩, hn⟩ := not_bddAbove_iff.mp hb (log (v.valuation ℚ q))
    exact ⟨y, hy, by rw [ey, ← exp_log eq, exp_le_exp]; exact hn.le⟩

/-- One nonzero element of H controls integrality at almost all primes. -/
theorem exists_finitePart : ∃ a : FinitePart, subgroup a = H := by
  choose a ha using local_bound H
  obtain ⟨x, hx, hx'⟩ := exists_nonzero H
  have hfin : ∀ᶠ v in Filter.cofinite, a v ∈ v.adicCompletionIntegers ℚ := by
    filter_upwards [(algebraMap ℚ FinitePart x⁻¹).cofinite_mem_adicCompletionIntegers] with v hv
    change size (algebraMap ℚ FinitePart x⁻¹) v ≤ 1 at hv
    rw [size_principal, map_inv₀] at hv
    have hp := (v.valuation ℚ).pos_iff.mpr hx'
    have h := (ha v x).mpr ⟨x, hx, le_rfl⟩
    change Valued.v (a v) ≤ 1
    exact (one_mul _).ge.trans ((mul_le_mul_left ((inv_le_one₀ hp).mp hv) _).trans h)
  refine ⟨⟨a, hfin⟩, ?_⟩
  ext q
  exact (forall_congr' fun v => ha v q).trans (local_global H q).symm

theorem rank_surjective : Function.Surjective rank := by
  rintro ⟨H, hH⟩
  obtain ⟨a, rfl⟩ := exists_finitePart H
  exact ⟨a, rfl⟩

end ArithmeticTensor.RationalAdele
