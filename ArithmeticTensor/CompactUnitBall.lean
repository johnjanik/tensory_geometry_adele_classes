module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Topology.Algebra.Group.Compact

/-!
# Compact unit balls from finite approximation

A single finite cover at the radius of a nonzero contracting scalar
suffices. Iterating after rescaling gives total boundedness. The cover
can be checked on a dense subfield.
-/

@[expose] public section

noncomputable section

namespace ArithmeticTensor

open Metric

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

omit [IsUltrametricDist E] in
private theorem finite_net (q : E) (hp : 0 < ‖q‖) (D : Set E) (hD : D.Finite)
    (approx : ∀ x : E, ‖x‖ ≤ 1 → ∃ d ∈ D, ‖x - d‖ ≤ ‖q‖) (n : ℕ) :
    ∃ S : Set E, S.Finite ∧ ∀ x : E, ‖x‖ ≤ 1 → ∃ s ∈ S, ‖x - s‖ ≤ ‖q‖ ^ n := by
  induction n with
  | zero =>
    exact ⟨{0}, Set.finite_singleton _, fun x hx => ⟨0, rfl, by simpa using hx⟩⟩
  | succ n ih =>
    obtain ⟨S, hS, h⟩ := ih
    refine ⟨(fun p : E × E => p.1 + p.2 * q) '' (D ×ˢ S), (hD.prod hS).image _, ?_⟩
    intro x hx
    obtain ⟨d, hd, hxd⟩ := approx x hx
    have hu : ‖(x - d) / q‖ ≤ 1 := by rwa [norm_div, div_le_one₀ hp]
    obtain ⟨s, hs, hxs⟩ := h _ hu
    refine ⟨d + s * q, ⟨(d, s), ⟨hd, hs⟩, rfl⟩, ?_⟩
    rw [← sub_sub, ← div_mul_cancel₀ (x - d) (norm_pos_iff.mp hp), ← sub_mul, norm_mul, pow_succ]
    exact mul_le_mul_of_nonneg_right hxs hp.le

/-- Finite approximation on K yields compactness in its completion E. -/
theorem compact_unit_ball [CompleteSpace E] {K : Type*} [Field K] (i : K →+* E)
    (hd : DenseRange i) (q : K) (hp : 0 < ‖i q‖) (hq : ‖i q‖ < 1)
    (D : Set K) (hD : D.Finite) (approx : ∀ x : K, ‖i x‖ ≤ 1 → ∃ d ∈ D, ‖i (x - d)‖ ≤ ‖i q‖) :
    IsCompact (closedBall (0 : E) 1) := by
  have cover (x : E) (hx : ‖x‖ ≤ 1) : ∃ y ∈ i '' D, ‖x - y‖ ≤ ‖i q‖ := by
    obtain ⟨z, hz⟩ := Metric.denseRange_iff.mp hd x _ hp
    have h₁ : ‖i z‖ ≤ 1 := by
      rw [← dist_zero_right]
      exact (dist_triangle_max _ x _).trans (max_le
        (by rw [dist_comm]; exact (hz.trans hq).le) (by rwa [dist_zero_right]))
    obtain ⟨d, hd', he⟩ := approx z h₁
    refine ⟨i d, ⟨d, hd', rfl⟩, ?_⟩
    rw [← dist_eq_norm]
    exact (dist_triangle_max x (i z) _).trans (max_le hz.le (by rwa [dist_eq_norm, ← map_sub]))
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isClosed_closedBall.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hq
  obtain ⟨S, hS, h⟩ := finite_net (i q) hp _ (hD.image i) cover n
  refine ⟨S, hS, fun x hx => ?_⟩
  rw [mem_closedBall, dist_zero_right] at hx
  obtain ⟨s, hs, hxs⟩ := h x hx
  exact Set.mem_iUnion₂.mpr ⟨s, hs, mem_ball.mpr (by rw [dist_eq_norm]; exact hxs.trans_lt hn)⟩

end ArithmeticTensor
