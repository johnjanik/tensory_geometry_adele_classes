module

public import ArithmeticTensor.Covariant
public import ArithmeticTensor.HilbertTotal
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The regular covariant representation of an orbit

At a point x the coefficient f is diagonal on ℓ²(G), with entry f(j • x)
at j. The group acts by left translation. No freeness of the action,
local compactness, or countability of the group is needed.
-/

@[expose] public section

open scoped ZeroAtInfty ENNReal InnerProductSpace
noncomputable section

namespace ArithmeticTensor.Crossed.Orbit

variable (G : Type*) [Group G]

abbrev Space (G : Type*) := lp (fun _ : G => ℂ) 2

variable {G}

private theorem two_pos : 0 < (2 : ℝ≥0∞).toReal := by simp

/-- Left translation preserves the square sum by reindexing. -/
def shift (g : G) : Space G →ₗᵢ[ℂ] Space G where
  toFun ξ := ⟨fun j => ξ (g⁻¹ * j), memℓp_gen
    ((Equiv.mulLeft g⁻¹).summable_iff.mpr ((lp.memℓp ξ).summable two_pos))⟩
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  norm_map' ξ := by
    rw [lp.norm_eq_tsum_rpow two_pos, lp.norm_eq_tsum_rpow two_pos ξ]
    exact congrArg (fun r : ℝ => r ^ (1 / (2 : ℝ≥0∞).toReal))
      ((Equiv.mulLeft g⁻¹).tsum_eq (fun j => ‖ξ j‖ ^ (2 : ℝ≥0∞).toReal))

theorem shift_apply (g : G) (ξ : Space G) (j : G) : shift g ξ j = ξ (g⁻¹ * j) := rfl

def left (G : Type*) [Group G] : G →* unitary (Space G →L[ℂ] Space G) :=
  unitaryAction shift (fun ξ => lp.ext (funext fun j => by simp [shift_apply]))
    (fun g k ξ => lp.ext (funext fun j => by simp [shift_apply, mul_assoc]))

variable {X : Type*} [TopologicalSpace X] [MulAction G X]

theorem diag_bound (x : X) (f : C₀(X, ℂ)) (ξ : Space G) (j : G) :
    ‖f (j • x) * ξ j‖ ≤ ‖(‖f‖ • ξ) j‖ := by
  change _ ≤ ‖‖f‖ • ξ j‖
  rw [norm_mul, norm_smul, Real.norm_of_nonneg (norm_nonneg f)]
  exact mul_le_mul_of_nonneg_right (f.toBCF.norm_coe_le_norm _) (norm_nonneg _)

def diag (x : X) (f : C₀(X, ℂ)) : Space G →ₗ[ℂ] Space G where
  toFun ξ := ⟨fun j => f (j • x) * ξ j, (lp.memℓp (‖f‖ • ξ)).mono' (diag_bound x f ξ)⟩
  map_add' _ _ := lp.ext (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := lp.ext (funext fun _ => mul_left_comm _ _ _)

def diagonal (x : X) (f : C₀(X, ℂ)) : Space G →L[ℂ] Space G :=
  (diag x f).mkContinuous ‖f‖ fun ξ => by
    have h : ‖diag x f ξ‖ ≤ ‖‖f‖ • ξ‖ := lp.norm_mono two_ne_zero (diag_bound x f ξ)
    rwa [norm_smul, Real.norm_of_nonneg (norm_nonneg f)] at h

theorem diagonal_apply (x : X) (f : C₀(X, ℂ)) (ξ : Space G) (j : G) :
    diagonal x f ξ j = f (j • x) * ξ j := rfl

theorem diagonal_star (x : X) (f : C₀(X, ℂ)) :
    diagonal (G := G) x (star f) = star (diagonal x f) := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply ext_inner_right ℂ
  intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro j
  change ⟪star (f (j • x)) • ξ j, η j⟫_ℂ = ⟪ξ j, f (j • x) • η j⟫_ℂ
  rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_star]

variable (G)

def coefficients (x : X) : C₀(X, ℂ) →⋆ₙₐ[ℂ] (Space G →L[ℂ] Space G) where
  toFun := diagonal x
  map_zero' := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => zero_mul _)
  map_add' _ _ := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => add_mul _ _ _)
  map_smul' _ _ := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => mul_assoc _ _ _)
  map_mul' _ _ := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => mul_assoc _ _ _)
  map_star' := diagonal_star x

variable [ContinuousConstSMul G X]

def regular (x : X) : Pair G X (Space G) where
  π := coefficients G x
  U := left G
  commute g f := by
    apply ContinuousLinearMap.ext
    intro ξ
    apply lp.ext
    funext j
    change f ((g⁻¹ * j) • x) * ξ (g⁻¹ * j) = f (g⁻¹ • j • x) * ξ (g⁻¹ * j)
    rw [mul_smul]

variable {G}

theorem term_apply (x : X) (g : G) (f : C₀(X, ℂ)) (ξ : Space G) (j : G) :
    (regular G x).term g f ξ j = f (j • x) * ξ (g⁻¹ * j) := rfl

end ArithmeticTensor.Crossed.Orbit
