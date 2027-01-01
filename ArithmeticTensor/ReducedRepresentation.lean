module

public import ArithmeticTensor.FullReduced
public import ArithmeticTensor.CrossedCategory

/-!
# Descending representations to the reduced crossed product

For abelian G each representation of the full algebra descends uniquely.
This preserves the Hilbert spaces, the bounded intertwiners and
nondegeneracy. Composing with integration gives the reduced version
of the covariant representation correspondence.
-/

@[expose] public section

open scoped ZeroAtInfty ENNReal CStarAlgebra
noncomputable section
universe u v

namespace ArithmeticTensor.Crossed

variable (G : Type u) (X : Type v) [CommGroup G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

open CategoryTheory

variable {G X} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Precomposition with the inverse of the regular quotient. -/
def descend {A : Type*} [NonUnitalCStarAlgebra A] (ρ : Full G X →⋆ₙₐ[ℂ] A) :
    Reduced G X →⋆ₙₐ[ℂ] A :=
  ρ.comp (fullReducedEquiv G X).symm.toNonUnitalStarAlgHom

@[simp] theorem descend_reduction {A : Type*} [NonUnitalCStarAlgebra A]
    (ρ : Full G X →⋆ₙₐ[ℂ] A) (a : Full G X) : descend ρ (reduction G X a) = ρ a := by
  rw [descend, NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
    fullReducedEquiv_symm_reduction]

theorem descend_nondegenerate (ρ : Rep G X H) : Nondegenerate (descend ρ) ↔ Nondegenerate ρ := by
  constructor
  · intro h
    apply Total.of_closed
    intro S hc hs
    apply Total.mem h hc
    rintro ⟨b, ξ⟩
    exact hs ((fullReducedEquiv G X).symm b, ξ)
  · intro h
    apply Total.of_closed
    intro S hc hs
    apply Total.mem h hc
    rintro ⟨a, ξ⟩
    change ρ a ξ ∈ S
    rw [← descend_reduction]
    exact hs (reduction G X a, ξ)

theorem reduced_hom_ext {A : Type*} [NonUnitalCStarAlgebra A]
    {φ ψ : Reduced G X →⋆ₙₐ[ℂ] A}
    (h : ∀ g f, φ (Reduced.monomial g f) = ψ (Reduced.monomial g f)) : φ = ψ := by
  have he : φ.comp (reduction G X) = ψ.comp (reduction G X) := hom_ext h
  apply NonUnitalStarAlgHom.ext
  intro b
  obtain ⟨a, rfl⟩ := (reduction_bijective G X).surjective b
  exact DFunLike.congr_fun he a

variable {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

theorem Pair.reduced_integrated_unique (P : Pair G X L) :
    ∃! ρ : Reduced G X →⋆ₙₐ[ℂ] (L →L[ℂ] L),
      ∀ g f, ρ (Reduced.monomial g f) = P.π f * P.op g := by
  refine ⟨descend P.integrated, ?_, ?_⟩
  · intro g f
    rw [← reduction_monomial, descend_reduction, P.integrated_monomial]
  · intro ρ h
    apply reduced_hom_ext
    intro g f
    rw [h, ← reduction_monomial, descend_reduction, P.integrated_monomial]

variable (G X)

/-- Nondegenerate Hilbert space representations of the reduced algebra. -/
structure ReducedRepresentation where
  H : Hilbert.{u}
  ρ : Reduced G X →⋆ₙₐ[ℂ] (H.space →L[ℂ] H.space)
  nondegenerate : Nondegenerate ρ

instance : Category (ReducedRepresentation G X) where
  Hom P Q := {T : P.H.space →L[ℂ] Q.H.space // ∀ b ξ, T (P.ρ b ξ) = Q.ρ b (T ξ)}
  id P := ⟨ContinuousLinearMap.id ℂ _, fun _ _ => rfl⟩
  comp T S := ⟨S.val.comp T.val, by
    intro a x
    rw [ContinuousLinearMap.comp_apply, T.property, S.property]
    rfl⟩
  id_comp _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  comp_id _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  assoc _ _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)

def descent : Representation G X ⥤ ReducedRepresentation G X where
  obj P := ⟨P.H, descend P.ρ, (descend_nondegenerate P.ρ).mpr P.nondegenerate⟩
  map T := ⟨T.val, fun b => T.property ((fullReducedEquiv G X).symm b)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (descent G X).Faithful where
  map_injective {P Q} {_ _} h :=
    Subtype.ext (congrArg (fun t : (descent G X).obj P ⟶ (descent G X).obj Q => t.val) h)

instance : (descent G X).Full where
  map_surjective {P Q} T := by
    refine ⟨⟨T.val, ?_⟩, rfl⟩
    intro a ξ
    change T.val (P.ρ a ξ) = Q.ρ a (T.val ξ)
    rw [← descend_reduction P.ρ, ← descend_reduction Q.ρ]
    exact T.property _ _

instance : (descent G X).EssSurj where
  mem_essImage Q := by
    let ρ := Q.ρ.comp (reduction G X)
    have he : descend ρ = Q.ρ := by
      apply NonUnitalStarAlgHom.ext
      intro b
      obtain ⟨a, rfl⟩ := (reduction_bijective G X).surjective b
      exact descend_reduction ρ a
    have hn : Nondegenerate ρ :=
      (descend_nondegenerate ρ).mp (by rw [he]; exact Q.nondegenerate)
    refine ⟨⟨Q.H, ρ, hn⟩, ⟨eqToIso ?_⟩⟩
    exact congrArg (fun r : {σ : Reduced G X →⋆ₙₐ[ℂ] (Q.H.space →L[ℂ] Q.H.space) //
        Nondegenerate σ} => (⟨Q.H, r.val, r.property⟩ : ReducedRepresentation G X))
      (show (⟨descend ρ, (descend_nondegenerate ρ).mpr hn⟩ : {σ // Nondegenerate σ}) =
        ⟨Q.ρ, Q.nondegenerate⟩ from Subtype.ext he)

instance : (descent G X).IsEquivalence where

def fullReducedRepresentationEquivalence : Representation G X ≌ ReducedRepresentation G X :=
  (descent G X).asEquivalence

def reducedRepresentationEquivalence : Covariant G X ≌ ReducedRepresentation G X :=
  (representationEquivalence G X).trans (fullReducedRepresentationEquivalence G X)

end ArithmeticTensor.Crossed
