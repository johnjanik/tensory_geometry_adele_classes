module

public import ArithmeticTensor.ArithmeticFree
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Stabilizers in a general linear group

A frame of a rank-one semimodule identifies its full linear automorphism
group with the units. This argument also works after changing scalars
to an arbitrary commutative algebra over the tropical semiring.
-/

@[expose] public section

open scoped ArithmeticTensor TensorProduct
noncomputable section

namespace ArithmeticTensor

abbrev GL (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] := M ≃ₗ[R] M

namespace GL
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

def fixing (R : Type*) [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]
    (v : M) : Subgroup (GL R M) where
  carrier := {g | g v = v}
  one_mem' := rfl
  mul_mem' {g _} hg hh := (congrArg g hh).trans hg
  inv_mem' {g} hg := g.symm_apply_eq.mpr (Eq.symm hg)

theorem mem_fixing (v : M) (g : GL R M) : g ∈ fixing R v ↔ g v = v := Iff.rfl

theorem fixing_zero : fixing R (0 : M) = ⊤ :=
  top_unique fun g _ => map_zero g

variable (e : M ≃ₗ[R] R)

theorem frame_apply (g : GL R M) (x : M) :
    e (g x) = e (g (e.symm 1)) * e x := by
  have h : e x • e.symm 1 = x := by
    apply e.injective
    rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
  calc
    e (g x) = e (g (e x • e.symm 1)) := congrArg (fun y => e (g y)) h.symm
    _ = _ := by rw [map_smul, map_smul, smul_eq_mul, mul_comm]

def coefficient (g : GL R M) : Rˣ where
  val := e (g (e.symm 1))
  inv := e (g.symm (e.symm 1))
  val_inv := by rw [← frame_apply, g.apply_symm_apply, e.apply_symm_apply]
  inv_val := by rw [← frame_apply, g.symm_apply_apply, e.apply_symm_apply]

/-- No linear automorphisms of a free line are missed by rescaling. -/
def rescale : Rˣ ≃* GL R M where
  toFun u := LinearEquiv.smulOfUnit u
  invFun := coefficient e
  left_inv u := by
    apply Units.ext
    change e ((u : R) • e.symm 1) = u
    rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
  right_inv g := by
    apply LinearEquiv.ext
    intro x
    apply e.injective
    change e (e (g (e.symm 1)) • x) = _
    rw [map_smul, smul_eq_mul, frame_apply e g x]
  map_mul' u w := by
    apply LinearEquiv.ext
    intro x
    exact mul_smul (u : R) (w : R) x

theorem rescale_apply (u : Rˣ) (x : M) : rescale e u x = (u : R) • x := rfl

theorem rescale_mem (u : Rˣ) (x : M) :
    rescale e u ∈ fixing R x ↔ (u : R) * e x = e x := by
  rw [mem_fixing, ← e.injective.eq_iff, rescale_apply, map_smul, smul_eq_mul]

theorem fixing_of_unit {x : M} (hx : IsUnit (e x)) : fixing R x = ⊥ := by
  ext g
  obtain ⟨u,rfl⟩ := (rescale e).surjective g
  rw [rescale_mem, Subgroup.mem_bot, map_eq_one_iff _ (rescale e).injective]
  refine ⟨fun h => Units.ext (hx.mul_right_cancel (h.trans (one_mul _).symm)), ?_⟩
  rintro rfl
  exact one_mul _

open FiniteFree

/-- In max-plus notation a scalar unit is a translation by a real number. -/
def tropicalUnits : Multiplicative ℝ ≃* TropicalRealˣ where
  toFun c := unitT c.toAdd
  invFun u := .ofAdd (logT u)
  left_inv c := Multiplicative.toAdd.injective (valT_injective (valT_logT (unitT c.toAdd)))
  right_inv u := Units.ext (valT_logT u)
  map_mul' a b := Units.ext (valT_add a.toAdd b.toAdd)

def translations {V : Type*} [AddCommMonoid V] [Module TropicalReal V]
    (f : V ≃ₗ[TropicalReal] TropicalReal) :
    Multiplicative ℝ ≃* GL TropicalReal V := tropicalUnits.trans (rescale f)

theorem translations_apply {V : Type*} [AddCommMonoid V] [Module TropicalReal V]
    (f : V ≃ₗ[TropicalReal] TropicalReal) (c : ℝ) (v : V) :
    f (translations f (.ofAdd c) v) = valT c * f v := map_smul f (valT c) v

end GL
end ArithmeticTensor
