module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Isometries prescribed on a total family

For the inverse to integration, vectors of the form ρ(f δ_g)ξ need
not be linearly independent. Preservation of their Gram matrix suffices
to extend a prescribed map on these vectors uniquely by continuity.
-/

@[expose] public section

open scoped InnerProductSpace
noncomputable section

namespace ArithmeticTensor.Crossed

variable {ι H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- The finite linear combinations of a family are dense. -/
def Total (v : ι → H) : Prop := DenseRange (Finsupp.linearCombination ℂ v)

namespace Total

variable {v w : ι → H}

theorem ext (hv : Total v) {A B : H →L[ℂ] L} (h : ∀ i, A (v i) = B (v i)) : A = B := by
  apply DFunLike.coe_injective
  apply DenseRange.equalizer hv A.continuous B.continuous
  funext c
  simp only [Function.comp_apply]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single i r => rw [Finsupp.linearCombination_single, map_smul, map_smul, h]

theorem induction (hv : Total v) {p : H → Prop} (closed : IsClosed {x | p x})
    (hz : p 0) (ha : ∀ x y, p x → p y → p (x + y))
    (hs : ∀ (r : ℂ) x, p x → p (r • x)) (h : ∀ i, p (v i)) (x : H) : p x := by
  refine closure_minimal (s := Set.range (Finsupp.linearCombination ℂ v)) ?_ closed (hv x)
  rintro _ ⟨c, rfl⟩
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact hz
  | add a b h₁ h₂ => rw [map_add]; exact ha _ _ h₁ h₂
  | single i r => rw [Finsupp.linearCombination_single]; exact hs _ _ (h i)

theorem inner_linearCombination (h : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ)
    (a b : ι →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ w a, Finsupp.linearCombination ℂ w b⟫_ℂ =
    ⟪Finsupp.linearCombination ℂ v a, Finsupp.linearCombination ℂ v b⟫_ℂ := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, inner_add_left, inner_add_left, hc, hd]
  | single i r =>
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      inner_smul_left, inner_smul_left]
    apply congrArg
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => rw [map_add, map_add, inner_add_right, inner_add_right, hc, hd]
    | single j s =>
      rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        inner_smul_right, inner_smul_right, h]

theorem norm_linearCombination (h : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ) (a : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ w a‖ = ‖Finsupp.linearCombination ℂ v a‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    inner_linearCombination h]

variable [CompleteSpace H]

def extend (hv : Total v) (h : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ) : H →ₗᵢ[ℂ] H :=
  (Finsupp.linearCombination ℂ w).extendOfIsometry hv (norm_linearCombination h)

theorem extend_apply (hv : Total v) (h : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ) (i : ι) :
    hv.extend h (v i) = w i := by
  simpa only [extend, Finsupp.linearCombination_single, one_smul] using
    (Finsupp.linearCombination ℂ w).extendOfIsometry_eq hv (norm_linearCombination h)
      (Finsupp.single i 1)

end Total

variable {G : Type*} [Group G] [CompleteSpace H]

/-- Isometries satisfying the group laws are unitary. The adjoint is
the isometry for the inverse label. -/
def unitaryAction (S : G → H →ₗᵢ[ℂ] H) (one : ∀ x, S 1 x = x)
    (mul : ∀ g k x, S (g * k) x = S g (S k x)) : G →* unitary (H →L[ℂ] H) where
  toFun g := ⟨(S g).toContinuousLinearMap, by
    have adj : star (S g).toContinuousLinearMap = (S g⁻¹).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_right ℂ
      intro y
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      change ⟪x, S g y⟫_ℂ = ⟪S g⁻¹ x, y⟫_ℂ
      rw [← (S g).inner_map_map (S g⁻¹ x) y, ← mul, mul_inv_cancel, one]
    rw [Unitary.mem_iff, adj]
    constructor
    · apply ContinuousLinearMap.ext
      intro x
      change S g⁻¹ (S g x) = x
      rw [← mul, inv_mul_cancel, one]
    · apply ContinuousLinearMap.ext
      intro x
      change S g (S g⁻¹ x) = x
      rw [← mul, mul_inv_cancel, one]⟩
  map_one' := Subtype.ext (ContinuousLinearMap.ext one)
  map_mul' g k := Subtype.ext (ContinuousLinearMap.ext (mul g k))

end ArithmeticTensor.Crossed
