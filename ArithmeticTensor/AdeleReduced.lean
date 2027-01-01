module

public import ArithmeticTensor.AdeleCrossedProduct
public import ArithmeticTensor.ReducedRepresentation
public import ArithmeticTensor.RegularEntries

/-!
# Full and reduced coordinate algebras of the adèle groupoid (page 2)

In both types of global field the discrete group of multipliers is
commutative. The comparison uses every source fiber, including the
one above zero, and preserves the coefficient convention π(f)U_k.
-/

@[expose] public section

open CategoryTheory
open scoped ZeroAtInfty
noncomputable section
universe u

namespace ArithmeticTensor

open Crossed

section NumberFields

open NumberField
open scoped NumberField.AdeleRing

variable (K : Type u) [Field K] [NumberField K]

/-- The reduced crossed product over all units of the transformation groupoid. -/
abbrev adeleReducedCrossedProduct := Reduced Kˣ 𝔸[K]

/-- The canonical map is an isometric complex star algebra equivalence. -/
def adeleFullReducedEquiv : adeleCrossedProduct K ≃⋆ₐ[ℂ] adeleReducedCrossedProduct K :=
  fullReducedEquiv Kˣ 𝔸[K]

theorem adeleFullReduced_isometry : Isometry (adeleFullReducedEquiv K) :=
  reduction_isometry Kˣ 𝔸[K]

def adeleFullReducedRepresentationEquivalence :
    Representation Kˣ 𝔸[K] ≌ ReducedRepresentation Kˣ 𝔸[K] :=
  fullReducedRepresentationEquivalence Kˣ 𝔸[K]

def adeleReducedRepresentationEquivalence :
    Covariant Kˣ 𝔸[K] ≌ ReducedRepresentation Kˣ 𝔸[K] :=
  reducedRepresentationEquivalence Kˣ 𝔸[K]

variable {K}

theorem adeleFullReduced_monomial (k : Kˣ) (f : C₀(𝔸[K], ℂ)) :
    adeleFullReducedEquiv K (monomial k f) = Reduced.monomial k f := rfl

theorem adeleRegularNorm (a : adeleCrossedProduct K) :
    ‖a‖ = ⨆ x : 𝔸[K], ‖(Orbit.regular Kˣ x).integrated a‖ :=
  regular_norm a

theorem adeleFourierExt {a b : adeleCrossedProduct K}
    (h : ∀ k : Kˣ, fourier k a = fourier k b) : a = b :=
  fourier_ext h

theorem adeleFourierFaithful (a : adeleCrossedProduct K) :
    fourier 1 (star a * a) = 0 ↔ a = 0 :=
  fourier_one_faithful a

theorem adeleReducedIntegratedForm {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : adeleCovariant K H) :
    ∃! ρ : adeleReducedCrossedProduct K →⋆ₙₐ[ℂ] (H →L[ℂ] H),
      ∀ k f, ρ (Reduced.monomial k f) = P.π f * P.op k :=
  P.reduced_integrated_unique

end NumberFields

namespace FunctionAdeles

variable (F : Type*) (K : Type u) [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

/-- The reduced crossed product over all units of the transformation groupoid. -/
abbrev adeleReducedCrossedProduct := Reduced Kˣ (AdeleRing F K)

/-- The canonical map is an isometric complex star algebra equivalence. -/
def adeleFullReducedEquiv : adeleCrossedProduct F K ≃⋆ₐ[ℂ] adeleReducedCrossedProduct F K :=
  fullReducedEquiv Kˣ (AdeleRing F K)

theorem adeleFullReduced_isometry : Isometry (adeleFullReducedEquiv F K) :=
  reduction_isometry Kˣ (AdeleRing F K)

def adeleFullReducedRepresentationEquivalence :
    Representation Kˣ (AdeleRing F K) ≌ ReducedRepresentation Kˣ (AdeleRing F K) :=
  fullReducedRepresentationEquivalence Kˣ (AdeleRing F K)

def adeleReducedRepresentationEquivalence :
    Covariant Kˣ (AdeleRing F K) ≌ ReducedRepresentation Kˣ (AdeleRing F K) :=
  reducedRepresentationEquivalence Kˣ (AdeleRing F K)

variable {F K}

theorem adeleFullReduced_monomial (k : Kˣ) (f : C₀(AdeleRing F K, ℂ)) :
    adeleFullReducedEquiv F K (monomial k f) = Reduced.monomial k f := rfl

theorem adeleRegularNorm (a : adeleCrossedProduct F K) :
    ‖a‖ = ⨆ x : AdeleRing F K, ‖(Orbit.regular Kˣ x).integrated a‖ :=
  regular_norm a

theorem adeleFourierExt {a b : adeleCrossedProduct F K}
    (h : ∀ k : Kˣ, fourier k a = fourier k b) : a = b :=
  fourier_ext h

theorem adeleFourierFaithful (a : adeleCrossedProduct F K) :
    fourier 1 (star a * a) = 0 ↔ a = 0 :=
  fourier_one_faithful a

theorem adeleReducedIntegratedForm {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : adeleCovariant F K H) :
    ∃! ρ : adeleReducedCrossedProduct F K →⋆ₙₐ[ℂ] (H →L[ℂ] H),
      ∀ k f, ρ (Reduced.monomial k f) = P.π f * P.op k :=
  P.reduced_integrated_unique

end FunctionAdeles
end ArithmeticTensor
