module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import ArithmeticTensor.ArithmeticCone

/-!
# The subgroup of rationals cut out by a finite adèle

For a finite adèle a let H(a) consist of q such that q a is integral at every
finite place. At any one place every locally allowed valuation occurs in
H(a). The proof clears the finitely many other denominators by an integer
which is a unit at the chosen place.
-/

@[expose] public section

open NumberField IsDedekindDomain HeightOneSpectrum WithZero
noncomputable section

namespace ArithmeticTensor.RationalAdele

abbrev Prime := HeightOneSpectrum (𝓞 ℚ)
abbrev FinitePart := FiniteAdeleRing (𝓞 ℚ) ℚ

/-- The multiplicative value group with zero, ordered as absolute values. -/
abbrev Γ := WithZero (Multiplicative ℤ)

def size (a : FinitePart) (v : Prime) : Γ := Valued.v (a v)

theorem size_mul (a b : FinitePart) (v : Prime) :
    size (a * b) v = size a v * size b v :=
  map_mul Valued.v (a v) (b v)

theorem size_principal (q : ℚ) (v : Prime) :
    size (algebraMap ℚ FinitePart q) v = v.valuation ℚ q :=
  valuedAdicCompletion_eq_valuation' _ _

def subgroup (a : FinitePart) : AddSubgroup ℚ where
  carrier := {q | ∀ v : Prime, v.valuation ℚ q * size a v ≤ 1}
  zero_mem' v := by rw [map_zero, zero_mul]; exact zero_le_one
  add_mem' {x y} hx hy v := by
    apply (mul_le_mul_left ((v.valuation ℚ).map_add x y) (size a v)).trans
    rw [max_mul]
    exact max_le (hx v) (hy v)
  neg_mem' {x} hx v := by rw [Valuation.map_neg]; exact hx v

theorem mem_subgroup (a : FinitePart) (q : ℚ) :
    q ∈ subgroup a ↔ ∀ v : Prime, v.valuation ℚ q * size a v ≤ 1 := Iff.rfl

theorem integral_iff (a : FinitePart) (q : ℚ) :
    q ∈ subgroup a ↔ ∀ v : Prime,
      (algebraMap ℚ FinitePart q * a) v ∈ v.adicCompletionIntegers ℚ := by
  change _ ↔ ∀ v : Prime, size (algebraMap ℚ FinitePart q * a) v ≤ 1
  simp only [mem_subgroup, size_mul, size_principal]

private theorem small_power {x y : Γ} (hx : x < 1) (hy : 1 < y) :
    ∃ n : ℕ, x ^ n * y ≤ 1 := by
  have h : x ≤ exp (-1 : ℤ) := by
    by_cases h : x = 0
    · rw [h]; exact zero_le
    rw [← exp_log h] at hx ⊢
    exact exp_le_exp.mpr (Int.le_sub_one_of_lt (exp_lt_one_iff.mp hx))
  have hy' := zero_lt_one.trans hy
  obtain ⟨n, hn⟩ := exists_exp_neg_natCast_lt (inv_ne_zero hy'.ne')
  refine ⟨n, (mul_le_mul_left ?_ y).trans (inv_mul_le_one (a := y))⟩
  apply (pow_le_pow_left h n).trans
  rw [← exp_nsmul, nsmul_eq_mul, mul_neg_one]
  exact hn.le

private theorem clear_one {v w : Prime} (hne : w ≠ v) (y : Γ) (hy : 1 < y) :
    ∃ d : 𝓞 ℚ, v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ d) = 1 ∧
      w.valuation ℚ (algebraMap (𝓞 ℚ) ℚ d) * y ≤ 1 := by
  have hn : ¬ w.asIdeal ≤ v.asIdeal :=
    fun h => hne (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isMaximal.ne_top h))
  obtain ⟨r, hr, hr'⟩ := Set.not_subset.mp hn
  have h := (w.valuation_lt_one_iff_mem (K := ℚ) r).mpr hr
  obtain ⟨n, hn⟩ := small_power h hy
  refine ⟨r ^ n, ?_, ?_⟩
  · rw [map_pow, map_pow, (v.valuation_eq_one_iff_notMem (K := ℚ)).mpr hr', one_pow]
  · rw [map_pow, map_pow]
    exact hn

private theorem clear_set (a : FinitePart) (v : Prime) {s : Set Prime} (hs : s.Finite)
    (bad : ∀ w ∈ s, 1 < size a w) (away : v ∉ s) :
    ∃ d : 𝓞 ℚ, v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ d) = 1 ∧
      ∀ w ∈ s, w.valuation ℚ (algebraMap (𝓞 ℚ) ℚ d) * size a w ≤ 1 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, by rw [map_one, map_one], by simp⟩
  | @insert w s _ _ ih =>
    obtain ⟨d, hd, hds⟩ := ih (fun i hi => bad i (Set.mem_insert_of_mem _ hi))
      (fun h => away (Set.mem_insert_of_mem _ h))
    have hne : w ≠ v := fun h => away (h ▸ Set.mem_insert w s)
    obtain ⟨e, he, hew⟩ := clear_one hne _ (bad w (Set.mem_insert w s))
    refine ⟨d * e, by rw [map_mul, map_mul, hd, he, one_mul], ?_⟩
    intro i hi
    rw [map_mul, map_mul]
    rcases Set.mem_insert_iff.mp hi with rfl | hi
    · exact (mul_le_mul_left (mul_le_of_le_one_left' (i.valuation_le_one (K := ℚ) d)) _).trans hew
    · exact (mul_le_mul_left (mul_le_of_le_one_right' (i.valuation_le_one (K := ℚ) e)) _).trans (hds i hi)

/-- Prescribe a valuation at v without violating any other integrality constraint. -/
theorem exists_at (a : FinitePart) (v : Prime) (r : Γ) (hr : r * size a v ≤ 1) :
    ∃ q ∈ subgroup a, v.valuation ℚ q = r := by
  obtain ⟨q, hq⟩ := v.valuation_surjective ℚ r
  let b := algebraMap ℚ FinitePart q * a
  have hb (w : Prime) : size b w = w.valuation ℚ q * size a w := by
    unfold b
    rw [size_mul, size_principal]
  have hs : {w | 1 < size b w}.Finite := b.finite_valued_one_lt
  have hv : ¬ 1 < size b v := by rw [hb, hq]; exact not_lt.mpr hr
  obtain ⟨d, hd, hd'⟩ := clear_set b v hs (fun _ h => h) hv
  refine ⟨algebraMap (𝓞 ℚ) ℚ d * q, ?_, by rw [map_mul, hd, one_mul, hq]⟩
  intro w
  rw [map_mul, mul_assoc, ← hb]
  rcases le_or_gt (size b w) 1 with h | h
  · exact mul_le_one (w.valuation_le_one (K := ℚ) d) h
  · exact hd' w h

theorem nontrivial_subgroup (a : FinitePart) : Nontrivial (subgroup a) := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (𝓞 ℚ)
  let v : Prime :=
    ⟨I, hI.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField ℚ)⟩
  have h : 0 < max 1 (size a v) := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨q, hq, eq⟩ := exists_at a v _ ((inv_mul_le_one₀ h).mpr (le_max_right _ _))
  refine ⟨⟨⟨q,hq⟩, 0, fun e => ?_⟩⟩
  have he : q = 0 := congrArg Subtype.val e
  rw [he, map_zero] at eq
  exact inv_ne_zero h.ne' eq.symm

def rank (a : FinitePart) : ArithmeticSite.RankGroup :=
  { carrier := subgroup a, nonzero := nontrivial_subgroup a }

/-- The subgroup recovers all local bounds, including an unrestricted place
where the component of a vanishes. -/
theorem subgroup_le_iff (a b : FinitePart) :
    subgroup a ≤ subgroup b ↔ ∀ v, size b v ≤ size a v := by
  constructor
  · intro h v
    have step (r : Γ) (hr : r * size a v ≤ 1) : r * size b v ≤ 1 := by
      obtain ⟨q, hq, hq'⟩ := exists_at a v r hr
      rw [← hq']
      exact (mem_subgroup b q).mp (h hq) v
    rcases eq_or_ne (size a v) 0 with ha | ha
    · rw [ha]
      by_contra! hb
      have hs := step (exp (1 : ℤ) * (size b v)⁻¹) (by rw [ha, mul_zero]; exact zero_le_one)
      rw [mul_assoc, inv_mul_cancel₀ hb.ne', mul_one, exp_le_one_iff] at hs
      exact one_pos.not_ge hs
    · exact (inv_mul_le_one₀ (pos_of_ne_zero ha)).mp (step _ inv_mul_le_one)
  · intro h q hq v
    exact (mul_le_mul_right (h v) _).trans ((mem_subgroup a q).mp hq v)

theorem subgroup_eq_iff (a b : FinitePart) :
    subgroup a = subgroup b ↔ ∀ v, size a v = size b v := by
  rw [le_antisymm_iff, subgroup_le_iff, subgroup_le_iff]
  exact ⟨fun h v => le_antisymm (h.2 v) (h.1 v), fun h => ⟨fun v => (h v).ge, fun v => (h v).le⟩⟩

end ArithmeticTensor.RationalAdele
