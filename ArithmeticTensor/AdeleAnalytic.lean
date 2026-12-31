module

public import ArithmeticTensor.AdeleCompact
public import ArithmeticTensor.AdeleCrossedProduct
public import ArithmeticTensor.CrossedSeparation
public import ArithmeticTensor.FunctionCompact
public import ArithmeticTensor.FunctionReconstruction

/-!
# Noncommutativity of the complex adèle crossed product

The orbit representation is nondegenerate at every adèle, including
the origin. At the unit adèle a nonidentity multiplier moves the point,
so a coefficient separating the two points detects a nonzero commutator.
-/

@[expose] public section

open scoped ZeroAtInfty
noncomputable section

namespace ArithmeticTensor

open Crossed

section NumberFields

open NumberField
open scoped NumberField.AdeleRing

variable (K : Type*) [Field K] [NumberField K]

theorem adeleOrbit_nondegenerate (a : 𝔸[K]) : Nondegenerate (Orbit.regular Kˣ a).π := by
  have := adeleHausdorff K
  have := adeleLocallyCompact K
  exact Orbit.regular_nondegenerate Kˣ a

theorem adeleNoncommuting {k : Kˣ} (hk : k ≠ 1) :
    ∃ f : C₀(𝔸[K], ℂ), coeff Kˣ f * monomial k f ≠ monomial k f * coeff Kˣ f := by
  have := adeleHausdorff K
  have := adeleLocallyCompact K
  have : Nontrivial 𝔸[K] := (AdeleRing.algebraMap_injective (𝓞 K) K).nontrivial
  apply noncommuting (x := (1 : 𝔸[K]))
  intro he
  have hm : k⁻¹ ∈ MulAction.stabilizer Kˣ (1 : 𝔸[K]) := he
  rw [adele_stabilizer_of_ne_zero one_ne_zero, Subgroup.mem_bot, inv_eq_one] at hm
  exact hk hm

theorem adeleCrossedProduct_noncommutative :
    ∃ a b : adeleCrossedProduct K, a * b ≠ b * a := by
  let k := Units.mk0 (2 : K) two_ne_zero
  have hk : k ≠ 1 := by
    intro e
    have h : (2 : K) = 1 := congrArg Units.val e
    norm_num at h
  obtain ⟨f, h⟩ := adeleNoncommuting K hk
  exact ⟨coeff Kˣ f, monomial k f, h⟩

end NumberFields

namespace FunctionAdeles

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

theorem adeleOrbit_nondegenerate (a : AdeleRing F K) :
    Nondegenerate (Orbit.regular Kˣ a).π := by
  have := adeleLocallyCompact F K
  exact Orbit.regular_nondegenerate Kˣ a

theorem adeleNoncommuting {k : Kˣ} (hk : k ≠ 1) :
    ∃ f : C₀(AdeleRing F K, ℂ), coeff Kˣ f * monomial k f ≠ monomial k f * coeff Kˣ f := by
  have := adeleLocallyCompact F K
  apply noncommuting (x := (1 : AdeleRing F K))
  intro he
  have hm : k⁻¹ ∈ MulAction.stabilizer Kˣ (1 : AdeleRing F K) := he
  rw [adele_stabilizer_of_ne_zero one_ne_zero, Subgroup.mem_bot, inv_eq_one] at hm
  exact hk hm

theorem adeleCrossedProduct_noncommutative :
    ∃ a b : adeleCrossedProduct F K, a * b ≠ b * a := by
  obtain ⟨v, hv⟩ := infinity_nonempty F K
  let x := algebraMap (RatFunc F) K RatFunc.X
  have hx : 1 < v.abv x := hv
  let k := Units.mk0 x (v.abv.pos_iff.mp (zero_lt_one.trans hx))
  have hk : k ≠ 1 := by
    intro e
    have h : x = 1 := congrArg Units.val e
    rw [h, map_one] at hx
    exact lt_irrefl _ hx
  obtain ⟨f, h⟩ := adeleNoncommuting F K hk
  exact ⟨coeff Kˣ f, monomial k f, h⟩

end FunctionAdeles
end ArithmeticTensor
