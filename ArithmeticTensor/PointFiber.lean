module

public import ArithmeticTensor.PointOps
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # Extension of scalars at an arbitrary geometric point -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v

namespace ArithmeticTensor.Topos

variable {C : Type v} [Category.{u} C] [HasFiniteLimits C] {O : Scalars C}
  {R : Type u} [CommSemiring R]

namespace Point

variable {p q s : Point O R} {M N H : SMod O}
  {V : Type u} [AddCommMonoid V] [Module R V]

open scoped TensorProduct

def fiber (p : Point O R) (M : SMod O) : SemimoduleCat.{u} R :=
  letI : Algebra (p.inv.obj O.obj) R := p.χ.toAlgebra
  SemimoduleCat.of R (R ⊗[p.inv.obj O.obj] p.inv.obj M.obj)

def germ (p : Point O R) (M : SMod O) : p.inv.obj M.obj →ₛₗ[p.χ] p.fiber M :=
  letI : Algebra (p.inv.obj O.obj) R := p.χ.toAlgebra
  { toFun := fun m => (1 : R) ⊗ₜ[p.inv.obj O.obj] m
    map_add' := fun m n => TensorProduct.tmul_add _ _ _
    map_smul' := fun r m => by
      change (1 : R) ⊗ₜ[p.inv.obj O.obj] (r • m) = p.χ r • ((1 : R) ⊗ₜ[p.inv.obj O.obj] m)
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def]
      rfl }

def desc (f : p.inv.obj M.obj →ₛₗ[p.χ] V) : p.fiber M →ₗ[R] V :=
  letI : Algebra (p.inv.obj O.obj) R := p.χ.toAlgebra
  letI : Module (p.inv.obj O.obj) V := Module.compHom V p.χ
  letI : IsScalarTower (p.inv.obj O.obj) R V := ⟨fun a r v => mul_smul (p.χ a) r v⟩
  let f' : p.inv.obj M.obj →ₗ[p.inv.obj O.obj] V := { f with map_smul' := f.map_smul' }
  f'.liftBaseChange R

@[simp] theorem desc_germ (f : p.inv.obj M.obj →ₛₗ[p.χ] V) (m : p.inv.obj M.obj) :
    desc f (p.germ M m) = f m := by
  change (1 : R) • f m = _
  exact one_smul R _

theorem fiber_ext {f h : p.fiber M →ₗ[R] V}
    (he : ∀ m, f (p.germ M m) = h (p.germ M m)) : f = h := by
  let _ : Algebra (p.inv.obj O.obj) R := p.χ.toAlgebra
  let _ : Module (p.inv.obj O.obj) V := Module.compHom V p.χ
  let _ : IsScalarTower (p.inv.obj O.obj) R V := ⟨fun a r v => mul_smul (p.χ a) r v⟩
  change (R ⊗[p.inv.obj O.obj] p.inv.obj M.obj →ₗ[R] V) at f h
  apply TensorProduct.AlgebraTensorModule.ext
  intro r m
  have hr : r ⊗ₜ[p.inv.obj O.obj] m = r • ((1 : R) ⊗ₜ[p.inv.obj O.obj] m) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hr, map_smul, map_smul]
  exact congrArg (r • ·) (he m)

def fiberMap (p : Point O R) (f : M ⟶ N) : p.fiber M →ₗ[R] p.fiber N :=
  desc ((p.germ N).comp (SMod.stalkMap p.inv f))

@[simp] theorem fiberMap_germ (f : M ⟶ N) (m : p.inv.obj M.obj) :
    p.fiberMap f (p.germ M m) = p.germ N (p.inv.map f.hom m) :=
  desc_germ _ _

/-- The evaluated fiber on the full category of internal semimodules. -/
def omega (p : Point O R) : SMod O ⥤ SemimoduleCat.{u} R where
  obj := p.fiber
  map f := SemimoduleCat.ofHom (p.fiberMap f)
  map_id M := by
    apply SemimoduleCat.hom_ext
    change p.fiberMap (𝟙 M) = LinearMap.id
    apply fiber_ext
    intro m
    rw [fiberMap_germ]
    change p.germ M (p.inv.map (𝟙 M.obj) m) = _
    rw [p.inv.map_id, types_id_apply, LinearMap.id_apply]
  map_comp {M N H} f g := by
    apply SemimoduleCat.hom_ext
    change p.fiberMap (f ≫ g) = (p.fiberMap g).comp (p.fiberMap f)
    apply fiber_ext
    intro m
    simp only [LinearMap.comp_apply, fiberMap_germ]
    exact congrArg (p.germ H) (p.inv.map_comp_apply f.hom g.hom m)

abbrev component (η : p.omega ⟶ q.omega) (M : SMod O) :
    p.fiber M →ₗ[R] q.fiber M := (η.app M).hom

theorem natural (η : p.omega ⟶ q.omega) (f : M ⟶ N) (v : p.fiber M) :
    component η N (p.fiberMap f v) = q.fiberMap f (component η M v) :=
  congrArg (fun h => SemimoduleCat.Hom.hom h v) (η.naturality f)

def unitVec (p : Point O R) : p.fiber (unit O) := p.germ (unit O) (1 : p.inv.obj O.obj)

def unitEval (p : Point O R) : p.fiber (unit O) →ₗ[R] R :=
  desc (M := unit O) (p := p) { p.χ with map_smul' := fun r a => map_mul p.χ r a }

theorem unitEval_germ (p : Point O R) (a : p.inv.obj O.obj) :
    p.unitEval (p.germ (unit O) a) = p.χ a := by
  exact desc_germ (p := p) (M := unit O)
    { p.χ with map_smul' := fun r b => map_mul p.χ r b } a

theorem germ_unit (p : Point O R) (a : p.inv.obj O.obj) :
    p.germ (unit O) a = p.χ a • p.unitVec := by
  exact (congrArg (p.germ (unit O)) (mul_one a).symm).trans
    ((p.germ (unit O)).map_smulₛₗ a (1 : p.inv.obj O.obj))

def unitEquiv (p : Point O R) : p.fiber (unit O) ≃ₗ[R] R := by
  apply LinearEquiv.ofLinearMap p.unitEval (LinearMap.toSpanSingleton R _ p.unitVec)
  · apply LinearMap.ext
    intro r
    change p.unitEval (r • p.germ (unit O) (1 : p.inv.obj O.obj)) = r
    rw [map_smul, unitEval_germ, map_one, smul_eq_mul, mul_one]
  · apply fiber_ext
    intro m
    change p.unitEval (p.germ (unit O) m) • p.unitVec = p.germ (unit O) m
    exact (congrArg (· • p.unitVec) (unitEval_germ p m)).trans (p.germ_unit m).symm

def Unital (η : p.omega ≅ q.omega) : Prop :=
  component η.hom (unit O) p.unitVec = q.unitVec

theorem Unital.symm {η : p.omega ≅ q.omega} (h : Unital η) : Unital η.symm := by
  unfold Unital
  rw [← show component η.hom (unit O) p.unitVec = q.unitVec from h]
  exact (η.app (unit O)).toLinearEquivₛ.symm_apply_apply _

end Point
end ArithmeticTensor.Topos
