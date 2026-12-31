module

public import ArithmeticTensor.CrossedCoefficients
public import ArithmeticTensor.CrossedCorrespondence
public import Mathlib.Topology.UrysohnsLemma

/-!
# Noncommutativity and orbit representations

On a locally compact Hausdorff space, compactly supported functions
separate points. Every orbit representation is nondegenerate, and a
single point moved by the action witnesses noncommutativity.
-/

@[expose] public section

open scoped ZeroAtInfty ENNReal
noncomputable section
universe u v

namespace ArithmeticTensor.Crossed

variable (G : Type u) (X : Type v) [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

open Filter Topology
variable {G X} [T2Space X] [LocallyCompactSpace X]

/-- Complex coefficients supported away from a given closed set. -/
theorem cutoff {x : X} {s : Set X} (hs : IsClosed s) (hx : x ∉ s) :
    ∃ f : C₀(X, ℂ), f x = 1 ∧ ∀ y ∈ s, f y = 0 := by
  obtain ⟨f, h₁, h₀, hc, _⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x)) hs (Set.disjoint_singleton_left.mpr hx)
  have h : Tendsto (fun y => (f y : ℂ)) (cocompact X) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hc.isCompact.compl_mem_cocompact] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero]
  refine ⟨⟨⟨_, Complex.continuous_ofReal.comp f.continuous⟩, h⟩, ?_, ?_⟩
  · exact (congrArg Complex.ofReal (h₁ (Set.mem_singleton x))).trans Complex.ofReal_one
  · exact fun y hy => (congrArg Complex.ofReal (h₀ hy)).trans Complex.ofReal_zero

theorem Orbit.regular_nondegenerate (G : Type u) [Group G] [MulAction G X]
    [ContinuousConstSMul G X] (x : X) : Nondegenerate (regular G x).π := by
  classical
  apply Total.of_closed
  intro S hc hv ξ
  have hi (i : G) : lp.single 2 i (ξ i) ∈ S := by
    obtain ⟨f, hf, _⟩ := cutoff (x := i • x) isClosed_empty (Set.notMem_empty _)
    let δ : Space G := lp.single 2 i (ξ i)
    have he : (regular G x).π f δ = δ := by
      apply lp.ext
      funext j
      change f (j • x) * δ j = δ j
      by_cases h : j = i
      · rw [h, hf, one_mul]
      · rw [show δ j = 0 from lp.single_apply_ne _ _ _ h, mul_zero]
    change δ ∈ S
    rw [← he]
    exact hv (f, δ)
  exact hc.mem_of_tendsto (lp.hasSum_single (by simp) ξ)
    (Eventually.of_forall fun _ => S.sum_mem fun i _ => hi i)

/-- A coefficient and a single supported group term need not commute.
No bare group generator is treated as an element of the nonunital algebra. -/
theorem noncommuting {g : G} {x : X} (hx : g⁻¹ • x ≠ x) :
    ∃ f : C₀(X, ℂ), coeff G f * monomial g f ≠ monomial g f * coeff G f := by
  obtain ⟨f, h₁, h₀⟩ := cutoff (x := x) isClosed_singleton
    (show x ∉ {g⁻¹ • x} from Ne.symm hx)
  refine ⟨f, fun h => ?_⟩
  rw [coeff_mul, coeff_apply, monomial_mul, mul_one] at h
  have e := congrArg (fun a : Full G X => fourier g a x) h
  simp only [fourier_monomial, mul_apply, translate_apply, h₁,
    h₀ _ (Set.mem_singleton _), one_mul] at e
  exact one_ne_zero e

end ArithmeticTensor.Crossed
