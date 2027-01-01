module

public import ArithmeticTensor.IntegratedForm
public import ArithmeticTensor.OrbitRepresentation

/-!
# The dense algebra of finite sums and its Fourier coefficients

Orbit representations read off each coefficient as a matrix entry.
This shows that no finite sums are lost in the universal completion.
The coefficient maps then extend contractively to the full algebra.
-/

@[expose] public section

open scoped ZeroAtInfty ENNReal
noncomputable section
universe u v

namespace ArithmeticTensor.Crossed

variable (G : Type u) (X : Type v) [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

variable {G X}

def termLinear (g : G) : C₀(X, ℂ) →ₗ[ℂ] Full G X where
  toFun := monomial g
  map_add' := monomial_add g
  map_smul' := monomial_smul g

/-- Finite support in the discrete group variable. -/
def polynomial : (G →₀ C₀(X, ℂ)) →ₗ[ℂ] Full G X :=
  Finsupp.lsum ℂ termLinear

@[simp] theorem polynomial_single (g : G) (f : C₀(X, ℂ)) :
    polynomial (Finsupp.single g f) = monomial g f :=
  Finsupp.lsum_single ℂ termLinear g f

theorem polynomial_eq_sum (a : G →₀ C₀(X, ℂ)) :
    polynomial a = ∑ g ∈ a.support, monomial g (a g) :=
  Finsupp.lsum_apply ℂ termLinear a

theorem Pair.integrated_polynomial {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (P : Pair G X H) (a : G →₀ C₀(X, ℂ)) :
    P.integrated (polynomial a) = ∑ g ∈ a.support, P.π (a g) * P.op g := by
  rw [polynomial_eq_sum]
  exact P.integrated_sum a.support id a

/-- The full norm on finitely supported functions, before taking the completion. -/
theorem norm_polynomial_eq (a : G →₀ C₀(X, ℂ)) :
    ‖polynomial a‖ = ⨆ P : Model G X, ‖∑ g ∈ a.support, P.pair.π (a g) * P.pair.op g‖ := by
  rw [universal_norm]
  exact iSup_congr fun P => congrArg norm (P.pair.integrated_polynomial a)

theorem norm_polynomial_le (a : G →₀ C₀(X, ℂ)) :
    ‖polynomial a‖ ≤ ∑ g ∈ a.support, ‖a g‖ := by
  rw [polynomial_eq_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_monomial_le _ _)

/-- Twisted convolution in the convention π(f)U_g. -/
theorem polynomial_mul (a b : G →₀ C₀(X, ℂ)) :
    polynomial a * polynomial b =
      ∑ g ∈ a.support, ∑ k ∈ b.support, monomial (g * k) (a g * translate g (b k)) := by
  rw [polynomial_eq_sum, polynomial_eq_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, monomial_mul]

theorem polynomial_star (a : G →₀ C₀(X, ℂ)) :
    star (polynomial a) =
      ∑ g ∈ a.support, monomial g⁻¹ (translate g⁻¹ (star (a g))) := by
  simp only [polynomial_eq_sum, star_sum, monomial_star]

theorem polynomial_dense : DenseRange (polynomial (G := G) (X := X)) := by
  let T := LinearMap.range (polynomial (G := G) (X := X))
  let S := T.topologicalClosure
  intro a
  change a ∈ S
  apply full_induction T.isClosed_topologicalClosure S.zero_mem (fun _ _ => S.add_mem)
    (fun c _ => S.smul_mem c) _ a
  intro g f
  exact T.le_topologicalClosure ⟨_, polynomial_single g f⟩

/-- The row indexed by 1 and the column indexed by g⁻¹ extract a_g(x).
This also works on orbits with stabilizers. -/
theorem matrix_entry [DecidableEq G] (a : G →₀ C₀(X, ℂ)) (g : G) (x : X) :
    (Orbit.regular G x).integrated (polynomial a) (lp.single 2 g⁻¹ 1) 1 = a g x := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    rfl
  | add a b ha hb =>
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) ha hb
  | single k f =>
    rw [polynomial_single]
    change (Orbit.regular G x).term k f _ 1 = _
    rw [Orbit.term_apply, one_smul, mul_one]
    by_cases h : g = k
    · subst k
      rw [lp.single_apply_self, mul_one, Finsupp.single_eq_same]
    · rw [lp.single_apply_ne _ _ _ (inv_injective.ne (Ne.symm h)), mul_zero,
        Finsupp.single_eq_of_ne h]
      rfl

/-- Any uniform bound on the regular operators bounds every coefficient. -/
theorem norm_coefficient_le_of_regular_bound (g : G) (a : G →₀ C₀(X, ℂ))
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x : X, ‖(Orbit.regular G x).integrated (polynomial a)‖ ≤ C) :
    ‖a g‖ ≤ C := by
  classical
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le hC).mpr
  intro x
  let δ : Orbit.Space G := lp.single 2 g⁻¹ 1
  let T := (Orbit.regular G x).integrated (polynomial a)
  rw [ZeroAtInftyContinuousMap.toBCF_apply, ← matrix_entry]
  calc
    ‖T δ 1‖ ≤ ‖T δ‖ := lp.norm_apply_le_norm two_ne_zero _ _
    _ ≤ ‖T‖ * ‖δ‖ := T.le_opNorm δ
    _ = ‖T‖ := by rw [show ‖δ‖ = 1 from (lp.norm_single two_pos _ _).trans norm_one, mul_one]
    _ ≤ C := h x

theorem norm_coefficient_le (g : G) (a : G →₀ C₀(X, ℂ)) : ‖a g‖ ≤ ‖polynomial a‖ :=
  norm_coefficient_le_of_regular_bound g a (norm_nonneg _) fun _ =>
    NonUnitalStarAlgHom.norm_apply_le _ _

/-- A contractive map on the dense algebra extends to the completion. -/
theorem extend_coefficient {D E B : Type*} [NonUnitalCStarAlgebra E]
    [NonUnitalCStarAlgebra B] (g : D) (e : (D →₀ B) →ₗ[ℂ] E) (hd : DenseRange e)
    (h : ∀ b, ‖b g‖ ≤ ‖e b‖) :
    ∃ T : E →L[ℂ] B, (∀ b, T (e b) = b g) ∧ ∀ a, ‖T a‖ ≤ ‖a‖ := by
  let l : (D →₀ B) →ₗ[ℂ] B := FunLike.evalLinearMap ℂ (D →₀ B) g
  have hb (b) : ‖l b‖ ≤ 1 * ‖e b‖ := by rw [one_mul]; exact h b
  refine ⟨l.extendOfNorm e, LinearMap.extendOfNorm_eq hd ⟨1, hb⟩, fun a => ?_⟩
  exact (LinearMap.norm_extendOfNorm_apply_le hd 1 hb a).trans_eq (one_mul _)

theorem exists_fourier (g : G) :
    ∃ T : Full G X →L[ℂ] C₀(X, ℂ), (∀ b, T (polynomial b) = b g) ∧ ∀ a, ‖T a‖ ≤ ‖a‖ :=
  extend_coefficient (E := Full G X) (B := C₀(X, ℂ)) g polynomial polynomial_dense
    (norm_coefficient_le g)

/-- The g-th coefficient on the completed algebra. -/
def fourier (g : G) : Full G X →L[ℂ] C₀(X, ℂ) := (exists_fourier g).choose

theorem fourier_polynomial (g : G) (a : G →₀ C₀(X, ℂ)) : fourier g (polynomial a) = a g :=
  (exists_fourier g).choose_spec.1 a

theorem fourier_contract (g : G) (a : Full G X) : ‖fourier g a‖ ≤ ‖a‖ :=
  (exists_fourier g).choose_spec.2 a

theorem polynomial_injective : Function.Injective (polynomial (G := G) (X := X)) := by
  intro a b h
  ext g
  rw [← fourier_polynomial g a, h, fourier_polynomial]

@[simp] theorem fourier_monomial (g : G) (f : C₀(X, ℂ)) : fourier g (monomial g f) = f := by
  rw [← polynomial_single, fourier_polynomial, Finsupp.single_eq_same]

@[simp] theorem norm_monomial (g : G) (f : C₀(X, ℂ)) : ‖monomial g f‖ = ‖f‖ := by
  refine le_antisymm (norm_monomial_le g f) ?_
  simpa only [fourier_monomial] using fourier_contract g (monomial g f)

theorem coeff_injective : Function.Injective (coeff G (X := X)) :=
  Function.LeftInverse.injective (g := fourier 1) (fun f => fourier_monomial 1 f)

end ArithmeticTensor.Crossed
