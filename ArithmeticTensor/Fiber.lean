module

public import ArithmeticTensor.Sheaf
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # Evaluated fibers of equivariant semimodule sheaves -/

@[expose] public section

open Filter Topology CategoryTheory
open scoped TensorProduct
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}

/-- Scalar extension at the evaluation of the structure sheaf. -/
def fiber (E : ESheaf B) (x : X) : SemimoduleCat.{u} R :=
  letI : Algebra (B.O x) R := (B.ev x).toAlgebra
  SemimoduleCat.of R (R ⊗[B.O x] E.M x)

/-- The canonical map from a stalk into its evaluated fiber. -/
def germ (E : ESheaf B) (x : X) : E.M x →ₛₗ[B.ev x] E.fiber x :=
  letI : Algebra (B.O x) R := (B.ev x).toAlgebra
  { toFun := fun m => (1 : R) ⊗ₜ[B.O x] m
    map_add' := fun m n => TensorProduct.tmul_add _ _ _
    map_smul' := fun r m => by
      change (1 : R) ⊗ₜ[B.O x] (r • m) = B.ev x r • ((1 : R) ⊗ₜ[B.O x] m)
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def]
      rfl }

variable {E F H : ESheaf B} {x y z : X}
  {V : Type*} [AddCommMonoid V] [Module R V]

/-- Extend a semilinear map uniquely along evaluation. -/
def desc (f : E.M x →ₛₗ[B.ev x] V) : E.fiber x →ₗ[R] V :=
  letI : Algebra (B.O x) R := (B.ev x).toAlgebra
  letI : Module (B.O x) V := Module.compHom V (B.ev x)
  letI : IsScalarTower (B.O x) R V := ⟨fun a r v => mul_smul (B.ev x a) r v⟩
  let f' : E.M x →ₗ[B.O x] V := { f with map_smul' := f.map_smul' }
  f'.liftBaseChange R

@[simp] theorem desc_germ (f : E.M x →ₛₗ[B.ev x] V) (m : E.M x) :
    desc f (E.germ x m) = f m := by
  change (1 : R) • f m = _
  exact one_smul R _

/-- Images of germs span the whole fiber, even for sheaves of infinite rank. -/
theorem fiber_ext {f h : E.fiber x →ₗ[R] V}
    (he : ∀ m, f (E.germ x m) = h (E.germ x m)) : f = h := by
  let _ : Algebra (B.O x) R := (B.ev x).toAlgebra
  let _ : Module (B.O x) V := Module.compHom V (B.ev x)
  let _ : IsScalarTower (B.O x) R V := ⟨fun a r v => mul_smul (B.ev x a) r v⟩
  change (R ⊗[B.O x] E.M x →ₗ[R] V) at f h
  apply TensorProduct.AlgebraTensorModule.ext
  intro r m
  have hr : r ⊗ₜ[B.O x] m = r • ((1 : R) ⊗ₜ[B.O x] m) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hr, map_smul, map_smul]
  exact congrArg (r • ·) (he m)

/-- The map on evaluated fibers induced by a sheaf morphism. -/
def fiberMap (f : E ⟶ F) (x : X) : E.fiber x →ₗ[R] F.fiber x :=
  desc ((F.germ x).comp (f.app x))

@[simp] theorem fiberMap_germ (f : E ⟶ F) (m : E.M x) :
    fiberMap f x (E.germ x m) = F.germ x (f.app x m) :=
  desc_germ _ _

/-- The fiber functor on the entire sheaf category. -/
def omega (B : Scalars R G X) (x : X) : ESheaf B ⥤ SemimoduleCat.{u} R where
  obj E := E.fiber x
  map f := SemimoduleCat.ofHom (fiberMap f x)
  map_id E := by
    apply SemimoduleCat.hom_ext
    apply fiber_ext
    intro m
    exact fiberMap_germ _ _
  map_comp {E F H} f h := by
    apply SemimoduleCat.hom_ext
    change fiberMap (f ≫ h) x = (fiberMap h x).comp (fiberMap f x)
    apply fiber_ext
    intro m
    simp only [LinearMap.comp_apply, fiberMap_germ]
    rfl

/-- Transport is linear after evaluation, even though it was semilinear on stalks. -/
def transport (E : ESheaf B) (g : G) (p : g • x = y) : E.fiber x →ₗ[R] E.fiber y :=
  desc (E := E) (x := x) {
    toFun := fun m => E.germ y (E.tr g p m)
    map_add' := fun m n => by rw [map_add, map_add]
    map_smul' := fun r m => by rw [map_smulₛₗ, map_smulₛₗ, B.ev_tr] }

@[simp] theorem transport_germ (g : G) (p : g • x = y) (m : E.M x) :
    E.transport g p (E.germ x m) = E.germ y (E.tr g p m) := by
  unfold transport
  rw [desc_germ]
  rfl

@[simp] theorem transport_one (E : ESheaf B) (x : X) :
    E.transport 1 (one_smul G x) = LinearMap.id := by
  apply fiber_ext
  intro m
  rw [transport_germ, E.tr_one, LinearMap.id_apply]

theorem transport_mul (E : ESheaf B) (g k : G) (p : g • x = y) (q : k • y = z) :
    (E.transport k q).comp (E.transport g p) =
      E.transport (k * g) (by rw [mul_smul, p, q]) := by
  apply fiber_ext
  intro m
  rw [LinearMap.comp_apply, transport_germ, transport_germ, transport_germ, E.tr_mul]

/-- The component of a natural transformation, as an ordinary linear map. -/
abbrev component (η : omega B x ⟶ omega B y) (E : ESheaf B) :
    E.fiber x →ₗ[R] E.fiber y := (η.app E).hom

theorem natural (η : omega B x ⟶ omega B y) (f : E ⟶ F) (v : E.fiber x) :
    component η F (fiberMap f x v) = fiberMap f y (component η E v) :=
  congrArg (fun h => SemimoduleCat.Hom.hom h v) (η.naturality f)

/-- Natural transport on all equivariant semimodule sheaves. -/
def shift (B : Scalars R G X) (g : G) (p : g • x = y) : omega B x ⟶ omega B y where
  app E := SemimoduleCat.ofHom (E.transport g p)
  naturality {E F} f := by
    apply SemimoduleCat.hom_ext
    change (F.transport g p).comp (fiberMap f x) = (fiberMap f y).comp (E.transport g p)
    apply fiber_ext
    intro m
    simp only [LinearMap.comp_apply, fiberMap_germ, transport_germ, f.equiv]

@[simp] theorem shift_one (B : Scalars R G X) (x : X) :
    shift B 1 (one_smul G x) = 𝟙 (omega B x) := by
  ext E : 2
  apply SemimoduleCat.hom_ext
  exact transport_one E x

theorem shift_mul (B : Scalars R G X) (g k : G) (p : g • x = y) (q : k • y = z) :
    shift B g p ≫ shift B k q = shift B (k * g) (by rw [mul_smul, p, q]) := by
  apply NatTrans.ext
  funext E
  apply SemimoduleCat.hom_ext
  exact transport_mul E g k p q

def shiftIso (B : Scalars R G X) (g : G) (p : g • x = y) : omega B x ≅ omega B y where
  hom := shift B g p
  inv := shift B g⁻¹ (by rw [← p, inv_smul_smul])
  hom_inv_id := by
    rw [shift_mul]
    simpa only [inv_mul_cancel] using (shift_one B x)
  inv_hom_id := by
    rw [shift_mul]
    simpa only [mul_inv_cancel] using (shift_one B y)

end ArithmeticTensor.ESheaf
