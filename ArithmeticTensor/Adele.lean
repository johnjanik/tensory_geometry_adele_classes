module

public import ArithmeticTensor.Tropical
public import ArithmeticTensor.Transport
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# The number field action on the adèles

The action is by field units on the entire adèle ring. In particular the
origin is retained and has full stabilizer. Page 3 uses this action groupoid
before passing to any quotient.
-/

@[expose] public section

open NumberField IsDedekindDomain CategoryTheory
open scoped NumberField.AdeleRing RestrictedProduct

noncomputable section

namespace ArithmeticTensor

variable (K : Type*) [Field K] [NumberField K]

/-- The finite restricted product and the infinite factors are Hausdorff. -/
theorem adeleHausdorff : T2Space 𝔸[K] :=
  inferInstanceAs <| T2Space (((v : InfinitePlace K) → v.Completion) ×
    (Πʳ w : HeightOneSpectrum (𝓞 K), [w.adicCompletion K, w.adicCompletionIntegers K]))

/-- Every multiplier fixes the origin. -/
theorem adele_stabilizer_zero : MulAction.stabilizer Kˣ (0 : 𝔸[K]) = ⊤ := by
  ext k
  simp [MulAction.mem_stabilizer_iff]

variable {K}

/-- The adèle need only be nonzero. It need not be an idèle. -/
theorem adele_stabilizer_of_ne_zero {a : 𝔸[K]} (ha : a ≠ 0) :
    MulAction.stabilizer Kˣ a = ⊥ :=
  Module.stabilizer_units_eq_bot_of_ne_zero K ha

/-- The regular tropical component with its open subspaces recovers the
arrows between any two adèles of a number field. -/
def adeleTransportEquiv (a b : 𝔸[K]) :
    (ActionCategory.objEquiv Kˣ 𝔸[K] a ⟶ ActionCategory.objEquiv Kˣ 𝔸[K] b) ≃
      {F : (Kˣ →₀ TropicalReal) →ₗc[TropicalReal] (Kˣ →₀ TropicalReal) // IsTransport a b F} := by
  letI : T2Space 𝔸[K] := adeleHausdorff K
  exact regularTransportEquiv TropicalReal Kˣ a b

end ArithmeticTensor
