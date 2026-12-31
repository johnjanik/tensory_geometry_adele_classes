module

public import ArithmeticTensor.IntegratedForm
public import ArithmeticTensor.HilbertTotal

/-!
# Recovering a covariant pair from a nondegenerate representation

On the dense span of ρ(f δ_g)ξ, move g to kg and f to its translate by k.
The star product identity proves that this preserves inner products. The
isometric extensions form a unitary group action without ever adjoining
a constant function to C₀(X, ℂ).
-/

@[expose] public section

open scoped ZeroAtInfty ENNReal
noncomputable section
universe u v

namespace ArithmeticTensor.Crossed

variable (G : Type u) (X : Type v) [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

open scoped InnerProductSpace CStarAlgebra

variable {G X} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The usual nondegeneracy condition, density of the linear span of π(A)H. -/
def Nondegenerate {A : Type*} [NonUnitalCStarAlgebra A]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  Total (fun p : A × H => π p.1 p.2)

omit [CompleteSpace H] in
theorem Total.of_closed {ι : Type*} {v : ι → H}
    (h : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ i, v i ∈ S) → ∀ x, x ∈ S) :
    Total v := by
  let T := LinearMap.range (Finsupp.linearCombination ℂ v)
  have hi (i : ι) : v i ∈ T.topologicalClosure := by
    apply T.le_topologicalClosure
    exact ⟨Finsupp.single i 1, by rw [Finsupp.linearCombination_single, one_smul]⟩
  exact fun x => h _ T.isClosed_topologicalClosure hi x

omit [CompleteSpace H] in
theorem Total.mem {ι : Type*} {v : ι → H} (h : Total v)
    {S : Submodule ℂ H} (hc : IsClosed (S : Set H)) (hi : ∀ i, v i ∈ S) (x : H) : x ∈ S :=
  h.induction hc S.zero_mem (fun _ _ => S.add_mem) (fun c _ => S.smul_mem c) hi x

namespace Rep

abbrev Label (G : Type*) (X : Type*) [TopologicalSpace X] (H : Type*) := G × C₀(X, ℂ) × H

def vectors (ρ : Rep G X H) (p : Label G X H) : H :=
  ρ (monomial p.1 p.2.1) p.2.2

theorem total {ρ : Rep G X H} (hρ : Nondegenerate ρ) : Total (vectors ρ) := by
  apply Total.of_closed
  intro S hc hv
  apply Total.mem hρ hc
  rintro ⟨a, ξ⟩
  change ρ a ξ ∈ S
  have hcont : Continuous (fun b => ρ b ξ) := (map_continuous ρ).clm_apply continuous_const
  apply full_induction (p := fun b => ρ b ξ ∈ S) (hc.preimage hcont) _ _ _ _ a
  · rw [map_zero]; exact S.zero_mem
  · intro b c hb hc'
    rw [map_add]
    exact S.add_mem hb hc'
  · intro c b hb
    rw [map_smul]
    exact S.smul_mem c hb
  · exact fun g f => hv (g, f, ξ)

def moved (ρ : Rep G X H) (k : G) (p : Label G X H) : H :=
  ρ (monomial (k * p.1) (translate k p.2.1)) p.2.2

theorem gram (ρ : Rep G X H) (k : G) (p q : Label G X H) :
    ⟪moved ρ k p, moved ρ k q⟫_ℂ = ⟪vectors ρ p, vectors ρ q⟫_ℂ := by
  have eq (a b : Full G X) (x y : H) :
      ⟪ρ a x, ρ b y⟫_ℂ = ⟪x, ρ (star a * b) y⟫_ℂ := by
    rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  unfold moved vectors
  rw [eq, eq, shift_star_mul]

variable {ρ : Rep G X H} (hρ : Nondegenerate ρ)

def shift (k : G) : H →ₗᵢ[ℂ] H := (total hρ).extend (gram ρ k)

theorem shift_apply (k g : G) (f : C₀(X, ℂ)) (ξ : H) :
    shift hρ k (ρ (monomial g f) ξ) = ρ (monomial (k * g) (translate k f)) ξ :=
  (total hρ).extend_apply (gram ρ k) (g, f, ξ)

theorem shift_one (ξ : H) : shift hρ 1 ξ = ξ := by
  have e : (shift hρ 1).toContinuousLinearMap = 1 := by
    apply (total hρ).ext
    rintro ⟨g, f, x⟩
    change shift hρ 1 (ρ (monomial g f) x) = ρ (monomial g f) x
    rw [shift_apply, one_mul, translate_one]
  exact DFunLike.congr_fun e ξ

theorem shift_mul (k l : G) (ξ : H) : shift hρ (k * l) ξ = shift hρ k (shift hρ l ξ) := by
  have e : (shift hρ (k * l)).toContinuousLinearMap =
      (shift hρ k).toContinuousLinearMap * (shift hρ l).toContinuousLinearMap := by
    apply (total hρ).ext
    rintro ⟨g, f, x⟩
    change shift hρ (k * l) (ρ (monomial g f) x) =
      shift hρ k (shift hρ l (ρ (monomial g f) x))
    rw [shift_apply, shift_apply, shift_apply, mul_assoc, translate_mul]
  exact DFunLike.congr_fun e ξ

/-- The unitary multiplier recovered from the nondegenerate representation. -/
def unitaries : G →* unitary (H →L[ℂ] H) :=
  unitaryAction (shift hρ) (shift_one hρ) (shift_mul hρ)

theorem multiply (g k : G) (f h : C₀(X, ℂ)) (ξ : H) :
    ρ (monomial g f) (ρ (monomial k h) ξ) =
      ρ (monomial (g * k) (f * translate g h)) ξ := by
  rw [← monomial_mul, map_mul]
  rfl

theorem restrict_apply (g : G) (f h : C₀(X, ℂ)) (ξ : H) :
    ρ (coeff G f) (ρ (monomial g h) ξ) = ρ (monomial g (f * h)) ξ := by
  rw [← coeff_mul, map_mul]
  rfl

def recover : Pair G X H where
  π := ρ.comp (coeff G)
  U := unitaries hρ
  commute k f := by
    apply (total hρ).ext
    rintro ⟨g, h, ξ⟩
    change shift hρ k (ρ (coeff G f) (ρ (monomial g h) ξ)) =
      ρ (coeff G (translate k f)) (shift hρ k (ρ (monomial g h) ξ))
    rw [restrict_apply, shift_apply, shift_apply, restrict_apply, map_mul]

theorem recover_term (g : G) (f : C₀(X, ℂ)) :
    (recover hρ).π f * (recover hρ).op g = ρ (monomial g f) := by
  apply (total hρ).ext
  rintro ⟨k, h, ξ⟩
  change ρ (coeff G f) (shift hρ g (ρ (monomial k h) ξ)) = ρ (monomial g f) (ρ (monomial k h) ξ)
  rw [shift_apply, restrict_apply, multiply]

theorem integrated_recover : (recover hρ).integrated = ρ :=
  hom_ext (recover_term hρ)

end Rep
end ArithmeticTensor.Crossed
