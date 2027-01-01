module

public import ArithmeticTensor.FullReduced

/-!
# Regular matrix entries and uniqueness of Fourier coefficients

For arbitrary discrete actions the regular quotient remembers exactly
the Fourier coefficients. For abelian actions they determine elements
of the full algebra, including limits of finite sums.
-/

@[expose] public section

open scoped ZeroAtInfty ENNReal CStarAlgebra
noncomputable section
universe u v

namespace ArithmeticTensor.Crossed

variable (G : Type u) (X : Type v) [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

open scoped InnerProductSpace
variable {G X}

section Entries

variable [DecidableEq G]

private theorem entry_polynomial (p : G →₀ C₀(X, ℂ)) (x : X) (i j : G) (z : ℂ) :
    (Orbit.regular G x).integrated (polynomial p) (lp.single 2 j z) i =
      p (i * j⁻¹) (i • x) * z := by
  induction p using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact (zero_mul _).symm
  | add p q hp hq =>
    rw [map_add, map_add, add_apply p q, add_apply (p _) (q _), add_mul]
    exact congrArg₂ (· + ·) hp hq
  | single g f =>
    rw [polynomial_single]
    change (Orbit.regular G x).term g f _ i = _
    rw [Orbit.term_apply]
    by_cases h : i * j⁻¹ = g
    · rw [h, Finsupp.single_eq_same,
        inv_mul_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp h), lp.single_apply_self]
    · have h' : g⁻¹ * i ≠ j := fun e =>
        h (mul_inv_eq_iff_eq_mul.mpr (inv_mul_eq_iff_eq_mul.mp e))
      rw [lp.single_apply_ne _ _ _ h', Finsupp.single_eq_of_ne h, mul_zero]
      exact (zero_mul _).symm

/-- The row i and column j use the coefficient at i j⁻¹ evaluated at i • x. -/
theorem regular_entry (a : Full G X) (x : X) (i j : G) (z : ℂ) :
    (Orbit.regular G x).integrated a (lp.single 2 j z) i =
      fourier (i * j⁻¹) a (i • x) * z := by
  have e : Continuous (fun f : C₀(X, ℂ) => f (i • x)) :=
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous.eval_const _
  have c : Continuous (fun ξ : Orbit.Space G => ξ i) :=
    (lp.lipschitzWith_one_eval 2 i).continuous
  refine polynomial_dense.induction_on a (isClosed_eq
    (c.comp ((map_continuous (Orbit.regular G x).integrated).clm_apply
      (continuous_const (y := (lp.single 2 j z : Orbit.Space G)))))
    ((e.comp (fourier (i * j⁻¹)).continuous).mul continuous_const)) ?_
  intro p
  simpa only [Function.comp_apply, fourier_polynomial] using entry_polynomial p x i j z

omit [Group G] in
private theorem op_ext {S T : Orbit.Space G →L[ℂ] Orbit.Space G}
    (h : ∀ j z, S (lp.single 2 j z) = T (lp.single 2 j z)) : S = T := by
  apply ContinuousLinearMap.ext
  intro ξ
  have hs := lp.hasSum_single (by simp) ξ
  exact (S.hasSum hs).unique ((T.hasSum hs).congr_fun fun j => h j (ξ j))

end Entries

/-- Equality in the regular quotient, without any amenability hypothesis. -/
theorem reduction_eq_iff_fourier (a b : Full G X) :
    reduction G X a = reduction G X b ↔ ∀ g, fourier g a = fourier g b := by
  classical
  constructor
  · intro he g
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply norm_le_zero_iff.mp
    refine (fourier_le_reduced g _).trans_eq ?_
    rw [map_sub, he, sub_self, norm_zero]
  · intro h
    apply Reduced.ext
    intro x
    rw [eval_reduction, eval_reduction]
    apply op_ext
    intro j z
    apply lp.ext
    funext i
    rw [regular_entry, regular_entry, h]

/-- Vanishing of the identity coefficient of a⋆a detects the regular kernel. -/
theorem fourier_one_star_mul_self_eq_zero (a : Full G X) :
    fourier 1 (star a * a) = 0 ↔ reduction G X a = 0 := by
  classical
  constructor
  · intro h
    apply Reduced.ext
    intro x
    rw [eval_reduction, map_zero]
    apply op_ext
    intro j z
    change (Orbit.regular G x).integrated a (lp.single 2 j z) = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    change ⟪_, (star ((Orbit.regular G x).integrated a) * (Orbit.regular G x).integrated a)
      (lp.single 2 j z)⟫_ℂ = 0
    rw [← map_star, ← map_mul, lp.inner_single_left, regular_entry, mul_inv_cancel, h]
    simp
  · intro h
    have hz : reduction G X (star a * a) = reduction G X 0 := by
      rw [map_mul, h, mul_zero, map_zero]
    exact ((reduction_eq_iff_fourier _ _).mp hz 1).trans (map_zero _)

section Abelian

variable {A : Type u} [CommGroup A] [MulAction A X] [ContinuousConstSMul A X]

theorem fourier_ext {a b : Full A X} (h : ∀ g, fourier g a = fourier g b) : a = b :=
  (reduction_bijective A X).injective ((reduction_eq_iff_fourier a b).mpr h)

theorem fourier_one_faithful (a : Full A X) : fourier 1 (star a * a) = 0 ↔ a = 0 := by
  rw [fourier_one_star_mul_self_eq_zero, ← map_zero (reduction A X),
    (reduction_bijective A X).injective.eq_iff]

end Abelian

end ArithmeticTensor.Crossed
