module

public import ArithmeticTensor.Adele
public import ArithmeticTensor.FunctionAdeleRing
public import ArithmeticTensor.CrossedCategory

/-!
# The complex coordinate algebra of the full adèle groupoid

The crossed product for number fields and global function fields uses
the same diagonal action as tropical reconstruction. The coefficient
algebra, tensor structure and representation categories are distinct.
-/

@[expose] public section

open CategoryTheory
open scoped ZeroAtInfty
noncomputable section
universe u

namespace ArithmeticTensor

section NumberFields

open NumberField
open scoped NumberField.AdeleRing

variable (K : Type u) [Field K] [NumberField K]

/-- C₀(𝔸[K], ℂ) ⋊ Kˣ for a number field. -/
abbrev adeleCrossedProduct := Crossed.Full Kˣ 𝔸[K]

abbrev adeleCovariant (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] := Crossed.Pair Kˣ 𝔸[K] H

def adeleRepresentationEquivalence :
    Crossed.Covariant Kˣ 𝔸[K] ≌ Crossed.Representation Kˣ 𝔸[K] :=
  Crossed.representationEquivalence Kˣ 𝔸[K]

variable {K} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem adeleCovariance (P : adeleCovariant K H) (k : Kˣ) (f : C₀(𝔸[K], ℂ)) :
    P.op k * P.π f * P.op k⁻¹ = P.π (Crossed.translate k f) :=
  P.covariance k f

theorem adelePullback (k : Kˣ) (f : C₀(𝔸[K], ℂ)) (a : 𝔸[K]) :
    Crossed.translate k f a = f (algebraMap K 𝔸[K] k.val⁻¹ * a) := by
  rw [Crossed.translate_apply, Units.smul_def, Algebra.smul_def, Units.val_inv_eq_inv_val]

theorem adeleIntegratedForm (P : adeleCovariant K H) :
    ∃! ρ : adeleCrossedProduct K →⋆ₙₐ[ℂ] (H →L[ℂ] H),
      ∀ k f, ρ (Crossed.monomial k f) = P.π f * P.op k :=
  P.integrated_unique

end NumberFields

namespace FunctionAdeles

variable (F : Type*) (K : Type u) [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

/-- The same construction on the restricted product over all places of K. -/
abbrev adeleCrossedProduct := Crossed.Full Kˣ (AdeleRing F K)

abbrev adeleCovariant (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] := Crossed.Pair Kˣ (AdeleRing F K) H

def adeleRepresentationEquivalence :
    Crossed.Covariant Kˣ (AdeleRing F K) ≌ Crossed.Representation Kˣ (AdeleRing F K) :=
  Crossed.representationEquivalence Kˣ (AdeleRing F K)

variable {F K} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem adeleCovariance (P : adeleCovariant F K H) (k : Kˣ) (f : C₀(AdeleRing F K, ℂ)) :
    P.op k * P.π f * P.op k⁻¹ = P.π (Crossed.translate k f) :=
  P.covariance k f

theorem adelePullback (k : Kˣ) (f : C₀(AdeleRing F K, ℂ)) (a : AdeleRing F K) :
    Crossed.translate k f a = f (algebraMap K (AdeleRing F K) k.val⁻¹ * a) := by
  rw [Crossed.translate_apply, Units.smul_def, Algebra.smul_def, Units.val_inv_eq_inv_val]

theorem adeleIntegratedForm (P : adeleCovariant F K H) :
    ∃! ρ : adeleCrossedProduct F K →⋆ₙₐ[ℂ] (H →L[ℂ] H),
      ∀ k f, ρ (Crossed.monomial k f) = P.π f * P.op k :=
  P.integrated_unique

end FunctionAdeles
end ArithmeticTensor
