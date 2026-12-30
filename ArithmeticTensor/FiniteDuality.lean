module

public import ArithmeticTensor.FiniteModels

/-!
# Computing the two finite free tensor duals (page 7)

Transport of matrices through presentations is independent of all
choices because the formula on the models commutes with every
intertwiner. The resulting group consists of Mathlib monoidal natural
automorphisms of the fixed-scalar functor on the original systems.
-/

@[expose] public section

open CategoryTheory Matrix Equiv
open scoped ArithmeticTensor MonoidalCategory Kronecker
noncomputable section

namespace ArithmeticTensor.FiniteFree

section
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def conjugate (P : Matrix J I TropicalReal) (Q : Matrix I J TropicalReal)
    (h : Q * P = 1) (k : P * Q = 1) (u : (Matrix I I TropicalReal)ˣ) :
    (Matrix J J TropicalReal)ˣ where
  val := P * u.val * Q
  inv := P * u.inv * Q
  val_inv := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q,
      h, Matrix.one_mul, ← Matrix.mul_assoc u.val, u.val_inv, Matrix.one_mul, k]
  inv_val := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q,
      h, Matrix.one_mul, ← Matrix.mul_assoc u.inv, u.inv_val, Matrix.one_mul, k]

omit [DecidableEq I] in
theorem cancel_iso {B C : Matrix K J TropicalReal}
    {P : Matrix J I TropicalReal} {Q : Matrix I J TropicalReal} (k : P * Q = 1)
    (e : B * P = C * P) : B = C := by
  have h := congrArg (fun M => M * Q) e
  rwa [Matrix.mul_assoc, Matrix.mul_assoc, k, Matrix.mul_one, Matrix.mul_one] at h

end

namespace Split

variable {R G : Type} [CommSemiring R] [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {σ : ℕ+ → R →+* R} (d : Split R (MaxPlus G) σ) (r : MaxPlus G →+* TropicalReal)
    [DivisibleWeights G] [Idempotent R] [Nontrivial R] [NoZeroDivisors R]

variable (z : Params G)

/-- Conjugate the weighted action along any chosen presentation. -/
def liftApp (X : System ℕ+ R σ) : (Matrix X.I X.I TropicalReal)ˣ :=
  conjugate _ _ (d.eval_inv r (d.present X)) (d.inv_eval r (d.present X))
    ((d.basisModel X).sym z)

theorem lift_test {C : Weighted G} {X : System ℕ+ R σ} (f : d.model C ⟶ X) :
    (d.liftApp r z X).val * d.evalMat r f = d.evalMat r f * (C.sym z).val := by
  let e := d.present X
  have h := d.sym_comm r z (f ≫ e.inv)
  rw [eval_comp] at h
  change d.evalMat r e.hom * ((d.basisModel X).sym z).val * d.evalMat r e.inv *
    d.evalMat r f = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (fun A => A * (C.sym z).val) ((congrArg
    (fun M : Matrix X.I X.I TropicalReal => M * d.evalMat r f) (d.inv_eval r e)).trans
      (Matrix.one_mul _))

theorem lift_model (C : Weighted G) : d.liftApp r z (d.model C) = C.sym z := by
  apply Units.ext
  have e := d.lift_test r z (𝟙 (d.model C))
  rwa [eval_id, Matrix.mul_one, Matrix.one_mul] at e

theorem lift_natural {X Y : System ℕ+ R σ} (f : X ⟶ Y) :
    (d.liftApp r z Y).val * d.evalMat r f = d.evalMat r f * (d.liftApp r z X).val := by
  apply cancel_iso (d.inv_eval r (d.present X))
  rw [Matrix.mul_assoc, Matrix.mul_assoc, lift_test, ← Matrix.mul_assoc (d.evalMat r f),
    ← eval_comp, lift_test]

theorem lift_unit : (d.liftApp r z (System.trivial σ)).val = 1 := by
  have e := d.lift_test r z d.modelUnit.hom
  have h : ((Weighted.line (0 : W G)).sym z).val = 1 := by
    rw [Weighted.sym_val]
    have p : Hat.action (Weighted.line (0 : W G)).p z.1 = 1 :=
      Equiv.ext fun _ => Subsingleton.elim _ _
    rw [p]
    simp only [ map_zero, valT_zero, mono_id]
  rw [h, Matrix.mul_one] at e
  apply cancel_iso (d.inv_eval r d.modelUnit)
  rwa [Matrix.one_mul]

omit [DivisibleWeights G] [Idempotent R] [Nontrivial R] [NoZeroDivisors R] in
theorem eval_tensor {C E : Weighted G} {X Y : System ℕ+ R σ}
    (f : d.model C ≅ X) (g : d.model E ≅ Y) :
    d.evalMat r (d.modelTensor C E ≪≫ (f ⊗ᵢ g)).hom =
      d.evalMat r f.hom ⊗ₖ d.evalMat r g.hom := by
  rw [Iso.trans_hom, eval_comp, eval_modelTensor]
  exact (Matrix.mul_one _).trans (System.map_kron f.hom.mat g.hom.mat (r.comp d.red))

theorem lift_tensor (X Y : System ℕ+ R σ) :
    (d.liftApp r z (System.tensor X Y)).val =
      (d.liftApp r z X).val ⊗ₖ (d.liftApp r z Y).val := by
  let f := d.present X
  let g := d.present Y
  let e := d.modelTensor _ _ ≪≫ (f ⊗ᵢ g)
  apply cancel_iso (d.inv_eval r e)
  rw [lift_test, Weighted.sym_tensor]
  have h := d.eval_tensor r f g
  change d.evalMat r e.hom = _ at h
  rw [h]
  exact (mul_kronecker_mul _ _ _ _).symm.trans
    ((congrArg₂ (fun A B => A ⊗ₖ B) (d.lift_test r z f.hom).symm
      (d.lift_test r z g.hom).symm).trans (mul_kronecker_mul _ _ _ _))

def liftSymmetry : d.TensorAut r :=
  d.assemble r (d.liftApp r z) (d.lift_natural r z) (d.lift_unit r z) (d.lift_tensor r z)

theorem lift_component (C : Weighted G) :
    d.component r (d.liftSymmetry r z) (d.model C) = C.sym z := d.lift_model r z C

theorem model_ext {a b : d.TensorAut r}
    (h : ∀ C, d.component r a (d.model C) = d.component r b (d.model C)) : a = b := by
  apply d.component_ext
  intro X
  apply Units.ext
  apply cancel_iso (d.inv_eval r (d.present X))
  rw [natural, natural, h]

/-- The comparison is multiplicative for ordinary composition of matrices. -/
def dual : Params G ≃* d.TensorAut r where
  toFun := d.liftSymmetry r
  invFun a := (d.restrictAut r a).params
  left_inv z := Weighted.sym_injective fun C =>
    ((d.restrictAut r (d.liftSymmetry r z)).reconstruct C).symm.trans (d.lift_component r z C)
  right_inv a := d.model_ext r fun C =>
    (d.lift_component r _ C).trans ((d.restrictAut r a).reconstruct C).symm
  map_mul' z w := d.model_ext r fun C => by
    rw [component_mul, lift_component, lift_component, lift_component, Weighted.sym_mul]
    rfl

end Split

/-- The arithmetic functor first reduces to the Booleans and then
extends to fixed real tropical scalars. -/
abbrev arithmeticFiber := arithmetic.omega booleanTropical

/-- Specialize global functions at zero, with the identity scalar map. -/
abbrev scalingFiber := scaling.omega (RingHom.id TropicalReal)

theorem trivial_character_dual (s : Multiplicative (W TrivialGroup →+ ℝ)) : 1 = s := by
  apply Multiplicative.toAdd.injective
  apply AddMonoidHom.ext
  intro w
  have h : w = 0 := AddMonoidHom.ext fun _ => Subsingleton.elim _ _
  rw [h, map_zero, map_zero]

def arithmeticDual : ↥(monoidalAut arithmeticFiber) ≃* Hat :=
  (arithmetic.dual booleanTropical).symm.trans
    { toFun := Prod.fst
      invFun := fun z => (z,1)
      left_inv := fun _ => Prod.ext rfl (trivial_character_dual _)
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }

def scalingDual : ↥(monoidalAut scalingFiber) ≃* Hat × Multiplicative (W ℝ →+ ℝ) :=
  (scaling.dual (RingHom.id TropicalReal)).symm

end ArithmeticTensor.FiniteFree
