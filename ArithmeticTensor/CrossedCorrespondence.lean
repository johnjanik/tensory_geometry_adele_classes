module

public import ArithmeticTensor.CrossedRecovery

/-!
# The representation correspondence for the full crossed product

Nondegenerate covariant pairs on H correspond bijectively to nondegenerate
representations of C₀(X, ℂ) ⋊ G on H. The same bounded operators intertwine
both descriptions, also between different Hilbert spaces.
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

namespace Pair

variable (P : Pair G X H)

/-- A nondegenerate coefficient action suffices, and is necessary. -/
theorem integrated_nondegenerate : Nondegenerate P.integrated ↔ Nondegenerate P.π := by
  constructor
  · intro h
    apply Total.of_closed
    intro S hc hπ
    apply Total.mem (Rep.total h) hc
    rintro ⟨g, f, ξ⟩
    exact hπ (f, P.op g ξ)
  · intro h
    apply Total.of_closed
    intro S hc hρ
    apply Total.mem h hc
    rintro ⟨f, ξ⟩
    change P.π f ξ ∈ S
    rw [← P.integrated_coeff]
    exact hρ (coeff G f, ξ)

theorem recover_integrated (h : Nondegenerate P.integrated) :
    Rep.recover h = P := by
  apply Pair.ext
  · exact NonUnitalStarAlgHom.ext P.integrated_coeff
  · apply MonoidHom.ext
    intro k
    apply Subtype.ext
    apply (Rep.total h).ext
    rintro ⟨g, f, ξ⟩
    change Rep.shift h k (P.integrated (monomial g f) ξ) = P.op k (P.term g f ξ)
    rw [Rep.shift_apply]
    exact DFunLike.congr_fun (P.shift_term k g f).symm ξ

end Pair

variable (G X H)

/-- The full integrated-form correspondence on a fixed Hilbert space. -/
def correspondence :
    {P : Pair G X H // Nondegenerate P.π} ≃ {ρ : Rep G X H // Nondegenerate ρ} where
  toFun P := ⟨P.val.integrated, P.val.integrated_nondegenerate.mpr P.property⟩
  invFun ρ := ⟨Rep.recover ρ.property, (Rep.recover ρ.property).integrated_nondegenerate.mp
    (by rw [Rep.integrated_recover]; exact ρ.property)⟩
  left_inv P := Subtype.ext (P.val.recover_integrated _)
  right_inv ρ := Subtype.ext (Rep.integrated_recover ρ.property)

variable {G X H} {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- Intertwining both parts of a covariant pair. -/
def Pair.Intertwines (P : Pair G X H) (Q : Pair G X L) (T : H →L[ℂ] L) : Prop :=
  (∀ f ξ, T (P.π f ξ) = Q.π f (T ξ)) ∧ ∀ g ξ, T (P.op g ξ) = Q.op g (T ξ)

/-- Intertwining the action of the full C⋆-algebra. -/
def Rep.Intertwines (ρ : Rep G X H) (σ : Rep G X L) (T : H →L[ℂ] L) : Prop :=
  ∀ a ξ, T (ρ a ξ) = σ a (T ξ)

variable {P : Pair G X H} {Q : Pair G X L} {T : H →L[ℂ] L}

theorem Pair.Intertwines.integrated (h : P.Intertwines Q T) :
    Rep.Intertwines P.integrated Q.integrated T := by
  intro a ξ
  have h₁ : Continuous (fun b => T (P.integrated b ξ)) :=
    T.continuous.comp ((map_continuous P.integrated).clm_apply continuous_const)
  have h₂ : Continuous (fun b => Q.integrated b (T ξ)) :=
    (map_continuous Q.integrated).clm_apply continuous_const
  apply full_induction (p := fun b => T (P.integrated b ξ) = Q.integrated b (T ξ))
    (isClosed_eq h₁ h₂) _ _ _ _ a
  · rw [map_zero, map_zero]
    exact map_zero T
  · intro b c hb hc
    rw [map_add, map_add]
    exact (map_add T (P.integrated b ξ) (P.integrated c ξ)).trans (congrArg₂ (· + ·) hb hc)
  · intro r b hb
    rw [map_smul, map_smul]
    exact (map_smul T r (P.integrated b ξ)).trans (congrArg (r • ·) hb)
  · intro g f
    change T (P.π f (P.op g ξ)) = Q.π f (Q.op g (T ξ))
    rw [h.1, h.2]

/-- In the reverse direction nondegeneracy of the source determines the
unitaries on a dense subspace. No surjectivity assumption on T is used. -/
theorem intertwines_iff (hP : Nondegenerate P.π) :
    P.Intertwines Q T ↔ Rep.Intertwines P.integrated Q.integrated T := by
  refine ⟨Pair.Intertwines.integrated, fun h => ⟨?_, ?_⟩⟩
  · intro f ξ
    rw [← P.integrated_coeff, ← Q.integrated_coeff]
    exact h _ _
  · intro g
    have he : T.comp (P.op g) = (Q.op g).comp T := by
      apply Total.ext hP
      rintro ⟨f, ξ⟩
      have e := h (coeff G f) ξ
      rw [P.integrated_coeff, Q.integrated_coeff] at e
      change T ((P.op g * P.π f) ξ) = Q.op g (T (P.π f ξ))
      rw [e]
      change _ = (Q.op g * Q.π f) (T ξ)
      rw [P.commute, Q.commute]
      exact h (monomial g (translate g f)) ξ
    exact fun ξ => DFunLike.congr_fun he ξ

end ArithmeticTensor.Crossed
