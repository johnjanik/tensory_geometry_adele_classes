module

public import ArithmeticTensor.CrossedSupport
public import ArithmeticTensor.ReducedCrossedProduct

/-!
# A bound for the full norm in terms of the regular norm

Repeatedly taking b ↦ b⋆b squares both norms exactly. This works in
nonunital C⋆-algebras and requires no normality assumption on b.
-/

@[expose] public section

open scoped ZeroAtInfty ENNReal CStarAlgebra
noncomputable section
universe u v

namespace ArithmeticTensor.Crossed

variable (G : Type u) (X : Type v) [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

open scoped Pointwise
variable {G X}

theorem norm_coefficient_le_reduced (g : G) (p : G →₀ C₀(X, ℂ)) :
    ‖p g‖ ≤ ‖reduction G X (polynomial p)‖ := by
  apply norm_coefficient_le_of_regular_bound g p (norm_nonneg _)
  intro x
  rw [← eval_reduction]
  exact NonUnitalStarAlgHom.norm_apply_le _ _

/-- All Fourier coefficients are contractive for the reduced norm. -/
theorem fourier_le_reduced (g : G) (a : Full G X) :
    ‖fourier g a‖ ≤ ‖reduction G X a‖ := by
  refine polynomial_dense.induction_on (p := fun b => ‖fourier g b‖ ≤ ‖reduction G X b‖)
    a (isClosed_le (fourier g).continuous.norm (map_continuous (reduction G X)).norm) ?_
  intro p
  rw [fourier_polynomial]
  exact norm_coefficient_le_reduced g p

theorem Supported.norm_le {s : Finset G} {a : Full G X} (ha : Supported s a) :
    ‖a‖ ≤ s.card * ‖reduction G X a‖ := by
  obtain ⟨p, hp, rfl⟩ := ha
  calc
    _ ≤ ∑ g ∈ p.support, ‖reduction G X (polynomial p)‖ :=
      (norm_polynomial_le p).trans (Finset.sum_le_sum fun g _ => norm_coefficient_le_reduced g p)
    _ = p.support.card * ‖reduction G X (polynomial p)‖ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hp)) (norm_nonneg _)

variable [DecidableEq G]

private theorem Supported.dyadic {s : Finset G} (hs : s⁻¹ = s) {a : Full G X}
    (ha : Supported s a) (k : ℕ) :
    ∃ b : Full G X, Supported (s ^ (2 ^ k)) b ∧ ‖b‖ = ‖a‖ ^ (2 ^ k) ∧
      ‖reduction G X b‖ = ‖reduction G X a‖ ^ (2 ^ k) := by
  induction k with
  | zero => exact ⟨a, by simpa using ha, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨b, hb, h₁, h₂⟩ := ih
    have hadj := hb.adjoint
    rw [← inv_pow, hs] at hadj
    have hd : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, Nat.mul_two]
    refine ⟨star b * b, ?_, ?_, ?_⟩
    · rw [hd, pow_add]
      exact hadj.mul hb
    · rw [CStarRing.norm_star_mul_self, h₁, hd, pow_add]
    · rw [map_mul, map_star, CStarRing.norm_star_mul_self, h₂, hd, pow_add]

/-- The cost of comparing dyadic powers is bounded by the number of words
of length 2^k after identifying all words with the same product in G. -/
theorem Supported.dyadic_bound {s : Finset G} (hs : s⁻¹ = s) {a : Full G X}
    (ha : Supported s a) (k : ℕ) :
    ‖a‖ ^ (2 ^ k) ≤ (s ^ (2 ^ k)).card * ‖reduction G X a‖ ^ (2 ^ k) := by
  obtain ⟨b, hb, h₁, h₂⟩ := ha.dyadic hs k
  rw [← h₁, ← h₂]
  exact hb.norm_le

end ArithmeticTensor.Crossed
