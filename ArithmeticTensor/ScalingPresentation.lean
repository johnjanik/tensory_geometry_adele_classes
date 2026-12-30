module

public import ArithmeticTensor.ScalingStages

/-!
# Comparing a semiring of germs with the scalar stalk

The comparison criterion keeps the choice of representatives internal.
Two labels have a common predecessor. After rescaling to this label,
the only equivalence relation left is ordinary equality of germs.
-/

@[expose] public section

open Filter Topology
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite.Model

structure Presentation (A : Model) (R : Type) [CommSemiring R] where
  send : A.H.Positive → charts →+* R
  rescale_eq (x : A.H.Positive) (n : ℕ+) (g : charts) :
    send x (rescale n g) = send (x.times n) g
  eq_iff (x : A.H.Positive) (f g : charts) :
    send x f = send x g ↔ f.val =ᶠ[𝓝 (A.place x)] g.val
  onto (r : R) : ∃ (x : A.H.Positive) (g : charts), send x g = r

namespace Presentation

variable {A : Model} {R : Type} [CommSemiring R] (P : A.Presentation R)

theorem agree {x y : A.H.Positive} {f g : charts} (h : A.stage x f = A.stage y g) :
    P.send x f = P.send y g := by
  obtain ⟨z, m, n, rfl, rfl⟩ := x.common y
  rw [← P.rescale_eq, ← P.rescale_eq, P.eq_iff, ← A.stage_eq_iff,
    A.stage_rescale, A.stage_rescale]
  exact h

def read (s : A.stalk scalars.obj) : R :=
  P.send (A.stage_cases s).choose (A.stage_cases s).choose_spec.choose

theorem read_stage (x : A.H.Positive) (g : charts) : P.read (A.stage x g) = P.send x g :=
  P.agree (A.stage_cases _).choose_spec.choose_spec

def hom : A.stalk scalars.obj →+* R where
  toFun := P.read
  map_zero' := by
    obtain ⟨x⟩ := (inferInstance : Nonempty A.H.Positive)
    simpa only [map_zero] using P.read_stage x 0
  map_one' := by
    obtain ⟨x⟩ := (inferInstance : Nonempty A.H.Positive)
    simpa only [map_one] using P.read_stage x 1
  map_add' s t := by
    obtain ⟨x, f, g, rfl, rfl⟩ := A.stage_cases₂ s t
    rw [← map_add, read_stage, read_stage, read_stage, map_add]
  map_mul' s t := by
    obtain ⟨x, f, g, rfl, rfl⟩ := A.stage_cases₂ s t
    rw [← map_mul, read_stage, read_stage, read_stage, map_mul]

theorem bijective : Function.Bijective P.hom := by
  change Function.Bijective P.read
  constructor
  · intro s t h
    obtain ⟨x, f, g, rfl, rfl⟩ := A.stage_cases₂ s t
    rwa [read_stage, read_stage, P.eq_iff, ← A.stage_eq_iff] at h
  · intro r
    obtain ⟨x, g, rfl⟩ := P.onto r
    exact ⟨_, P.read_stage x g⟩

def equiv : A.stalk scalars.obj ≃+* R := RingEquiv.ofBijective P.hom P.bijective

theorem equiv_stage (x : A.H.Positive) (g : charts) :
    P.equiv (A.stage x g) = P.send x g := P.read_stage x g

theorem equiv_local {U : Domain} (x : A.fiber.obj U) (s : functions U) (g : charts)
    (V : Domain) (hx : A.place x.val ∈ V.opens)
    (h : ∀ y : U.opens, y.val ∈ V.opens → s.val y = g.val y.val) :
    P.equiv (A.scalarGerm x s) = P.send x.val g := by
  rw [A.stage_local x s g V hx h, equiv_stage]

end Presentation
end ArithmeticTensor.ScalingSite.Model
