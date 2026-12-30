module

public import ArithmeticTensor.PointFiber
public import Mathlib.Algebra.Module.TransferInstance

/-!
# Direct images of semimodules at a point

The direct image of V has sections over X given by functions from the
inverse image of X to V. The character gives the pointwise scalar action.
We construct the transpose of every linear map out of the evaluated fiber.
-/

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

variable (p : Point O R) (V : Type u) [AddCommMonoid V] [Module R V] {X Y : C}

/-- The ordinary geometric adjunction, with functions on the right. -/
def sections (X : C) : (X ⟶ p.inv.rightAdjoint.obj V) ≃ (p.inv.obj X → V) :=
  ((Adjunction.ofIsLeftAdjoint p.inv).homEquiv X V).symm.trans
    { toFun := fun f => f
      invFun := fun f => ↾f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [AddCommMonoid V] [Module R V] in
theorem sections_pre (k : X ⟶ Y) (g : Y ⟶ p.inv.rightAdjoint.obj V) (t : p.inv.obj X) :
    p.sections V X (k ≫ g) t = p.sections V Y g (p.inv.map k t) :=
  ConcreteCategory.congr_hom
    ((Adjunction.ofIsLeftAdjoint p.inv).homEquiv_naturality_left_symm k g) t

def weights (X : C) : (X ⟶ O.obj) →+* (p.inv.obj X → R) where
  toFun r t := p.χ (p.inv.map r t)
  map_zero' := by ext t; simp only [Scalars.eval_zero, map_zero, Pi.zero_apply]
  map_one' := by ext t; simp only [Scalars.eval_one, map_one, Pi.one_apply]
  map_add' a b := by ext t; simp only [Scalars.eval_add, map_add, Pi.add_apply]
  map_mul' a b := by ext t; simp only [Scalars.eval_mul, map_mul, Pi.mul_apply]

section
local instance sectionAdd (X : C) :
    AddCommMonoid (X ⟶ p.inv.rightAdjoint.obj V) :=
  (p.sections V X).addCommMonoid

local instance sectionMod (X : C) :
    Module (X ⟶ O.obj) (X ⟶ p.inv.rightAdjoint.obj V) :=
  letI := Module.compHom (p.inv.obj X → V) (p.weights X)
  (p.sections V X).addEquiv.module _

omit [Module R V] in
theorem sections_zero (t : p.inv.obj X) :
    p.sections V X 0 t = 0 :=
  congrFun ((p.sections V X).apply_symm_apply 0) t

omit [Module R V] in
theorem sections_add (a b : X ⟶ p.inv.rightAdjoint.obj V) (t : p.inv.obj X) :
    p.sections V X (a + b) t = p.sections V X a t + p.sections V X b t :=
  congrFun ((p.sections V X).apply_symm_apply (p.sections V X a + p.sections V X b)) t

theorem sections_smul (r : X ⟶ O.obj) (a : X ⟶ p.inv.rightAdjoint.obj V) (t : p.inv.obj X) :
    p.sections V X (r • a) t = p.χ (p.inv.map r t) • p.sections V X a t :=
  congrFun ((p.sections V X).apply_symm_apply
    (fun s => p.χ (p.inv.map r s) • p.sections V X a s)) t

/-- The direct image with scalars restricted along the character. -/
def star : SMod O where
  obj := p.inv.rightAdjoint.obj V
  pre_zero {U W} k := by
    apply (p.sections V W).injective
    funext t
    rw [sections_pre, sections_zero, sections_zero]
  pre_add {U W} k a b := by
    apply (p.sections V W).injective
    funext t
    simp only [sections_pre, sections_add]
  pre_smul {U W} k r a := by
    apply (p.sections V W).injective
    funext t
    simp only [sections_pre, sections_smul, p.inv.map_comp_apply]

end

/-- Adjunction for underlying objects of the semimodule direct image. -/
def read (X : C) : (X ⟶ (p.star V).obj) ≃ (p.inv.obj X → V) :=
  p.sections V X

theorem read_pre (k : X ⟶ Y) (g : Y ⟶ (p.star V).obj) (t : p.inv.obj X) :
    p.read V X (k ≫ g) t = p.read V Y g (p.inv.map k t) :=
  p.sections_pre V k g t

theorem read_add (a b : X ⟶ (p.star V).obj) (t : p.inv.obj X) :
    p.read V X (a + b) t = p.read V X a t + p.read V X b t :=
  p.sections_add V a b t

theorem read_smul (r : X ⟶ O.obj) (a : X ⟶ (p.star V).obj) (t : p.inv.obj X) :
    p.read V X (r • a) t = p.χ (p.inv.map r t) • p.read V X a t :=
  p.sections_smul V r a t

def evaluateStalk : p.inv.obj (p.star V).obj →ₛₗ[p.χ] V where
  toFun := p.read V _ (𝟙 _)
  map_add' a b := by
    obtain ⟨U, t, x, y, rfl, rfl⟩ := samples₂ p.inv a b
    rw [← SMod.eval_add, ← read_pre, ← read_pre, ← read_pre]
    simp only [Category.comp_id, read_add]
  map_smul' r a := by
    obtain ⟨U, t, x, y, rfl, rfl⟩ := samples₂ p.inv r a
    rw [← SMod.eval_smul, ← read_pre, ← read_pre]
    simp only [Category.comp_id, read_smul]

def evaluate : p.fiber (p.star V) →ₗ[R] V :=
  desc (p.evaluateStalk V)

theorem evaluate_germ (g : X ⟶ (p.star V).obj) (t : p.inv.obj X) :
    p.evaluate V (p.germ (p.star V) (p.inv.map g t)) = p.read V X g t := by
  unfold evaluate
  rw [desc_germ]
  change p.read V _ (𝟙 _) (p.inv.map g t) = _
  rw [← read_pre, Category.comp_id]

variable {p V}

/-- Transpose under the geometric adjunction is internally linear. -/
def transpose (L : p.fiber M →ₗ[R] V) : M ⟶ p.star V where
  hom := (p.read V M.obj).symm (fun a => L (p.germ M a))
  add {U} a b := by
    apply (p.read V U).injective
    funext t
    simp only [read_add, read_pre, Equiv.apply_symm_apply, SMod.eval_add, map_add]
  scale {U} r a := by
    apply (p.read V U).injective
    funext t
    simp only [read_smul, read_pre, Equiv.apply_symm_apply, SMod.eval_smul,
      map_smulₛₗ, RingHom.id_apply]

theorem evaluate_transpose (L : p.fiber M →ₗ[R] V) (v : p.fiber M) :
    p.evaluate V (p.fiberMap (transpose L) v) = L v := by
  have h : (p.evaluate V).comp (p.fiberMap (transpose L)) = L := by
    apply fiber_ext
    intro m
    rw [LinearMap.comp_apply, fiberMap_germ, evaluate_germ]
    exact congrFun ((p.read V M.obj).apply_symm_apply (fun a => L (p.germ M a))) m
  exact LinearMap.congr_fun h v

end Point
end ArithmeticTensor.Topos
