module

public import ArithmeticTensor.PointOps

/-! # Transport of scalar stalks along natural transformations -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v

namespace ArithmeticTensor.Topos

variable {C : Type v} [Category.{u} C] [HasFiniteLimits C]

/-- Naturality on generalized elements ensures that changing the
inverse image induces a homomorphism of the scalar stalks. -/
def Scalars.map (O : Scalars C) {P Q : C ⥤ Type u}
    [PreservesFiniteLimits P] [PreservesFiniteLimits Q]
    (η : P ⟶ Q) : P.obj O.obj →+* Q.obj O.obj where
  toFun := η.app O.obj
  map_zero' := by
    have h := η.naturality_apply (0 : O.obj ⟶ O.obj) 0
    rwa [Scalars.eval_zero, Scalars.eval_zero] at h
  map_one' := by
    have h := η.naturality_apply (1 : O.obj ⟶ O.obj) 0
    rwa [Scalars.eval_one, Scalars.eval_one] at h
  map_add' a b := by
    obtain ⟨U, t, f, g, rfl, rfl⟩ := samples₂ P a b
    rw [← Scalars.eval_add, η.naturality_apply, Scalars.eval_add,
      η.naturality_apply, η.naturality_apply]
  map_mul' a b := by
    obtain ⟨U, t, f, g, rfl, rfl⟩ := samples₂ P a b
    rw [← Scalars.eval_mul, η.naturality_apply, Scalars.eval_mul,
      η.naturality_apply, η.naturality_apply]

end ArithmeticTensor.Topos
