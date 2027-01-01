module

public import ArithmeticTensor.CrossedCoefficients
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Controlling the group support of finite sums

Cancellations in a twisted convolution may remove terms. The pointwise
product of the two finite supports still bounds every surviving label.
-/

@[expose] public section

open scoped ZeroAtInfty ENNReal CStarAlgebra
noncomputable section
universe u v

namespace ArithmeticTensor.Crossed

variable (G : Type u) (X : Type v) [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

open scoped Pointwise

variable {G X}

/-- The element is a finite sum with group labels in s. -/
def Supported (s : Finset G) (a : Full G X) : Prop :=
  ∃ p : G →₀ C₀(X, ℂ), p.support ⊆ s ∧ polynomial p = a

namespace Supported

variable {s t : Finset G} {a b : Full G X}

theorem zero (s : Finset G) : Supported s (0 : Full G X) :=
  ⟨0, by simp, map_zero polynomial⟩

theorem add (ha : Supported s a) (hb : Supported s b) : Supported s (a + b) := by
  classical
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := hb
  exact ⟨p + q, Finsupp.support_add.trans (Finset.union_subset hp hq), map_add polynomial p q⟩

theorem sum {ι : Type*} {u : Finset ι} {v : ι → Full G X}
    (h : ∀ i ∈ u, Supported s (v i)) : Supported s (∑ i ∈ u, v i) :=
  Finset.sum_induction v (Supported s) (fun _ _ => add) (zero s) h

theorem of_mem {g : G} (hg : g ∈ s) (f : C₀(X, ℂ)) : Supported s (monomial g f) :=
  ⟨Finsupp.single g f, Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hg),
    polynomial_single g f⟩

variable [DecidableEq G]

theorem adjoint (ha : Supported s a) : Supported s⁻¹ (star a) := by
  obtain ⟨p, hp, rfl⟩ := ha
  rw [polynomial_star]
  exact sum fun _ hg => of_mem (Finset.inv_mem_inv (hp hg)) _

theorem mul (ha : Supported s a) (hb : Supported t b) : Supported (s * t) (a * b) := by
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := hb
  rw [polynomial_mul]
  exact sum fun _ hg => sum fun _ hk => of_mem (Finset.mul_mem_mul (hp hg) (hq hk)) _

end Supported

end ArithmeticTensor.Crossed
