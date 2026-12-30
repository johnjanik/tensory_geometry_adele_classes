module

public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.Algebra.Category.ModuleCat.Semi

/-!
# Internal algebra and inverse image at a point

Use generalized elements throughout. For example the operations on sections
of an internal semiring are natural in the test object. Yoneda identifies
such operations with arrows from finite products. A left exact functor to
sets thus evaluates the operations, and all equations can be checked on a
single common test object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v

namespace ArithmeticTensor.Topos

variable {C : Type v} [Category.{u} C]

structure Scalars (C : Type v) [Category.{u} C] where
  obj : C
  [ring (U : C) : CommSemiring (U ⟶ obj)]
  pre_zero {U V : C} (k : V ⟶ U) : k ≫ (0 : U ⟶ obj) = 0
  pre_one {U V : C} (k : V ⟶ U) : k ≫ (1 : U ⟶ obj) = 1
  pre_add {U V : C} (k : V ⟶ U) (a b : U ⟶ obj) : k ≫ (a + b) = k ≫ a + k ≫ b
  pre_mul {U V : C} (k : V ⟶ U) (a b : U ⟶ obj) : k ≫ (a * b) = (k ≫ a) * (k ≫ b)

attribute [instance] Scalars.ring

/-- All internal semimodules over the given internal commutative semiring. -/
structure SMod (O : Scalars C) where
  obj : C
  [addMon (U : C) : AddCommMonoid (U ⟶ obj)]
  [mod (U : C) : Module (U ⟶ O.obj) (U ⟶ obj)]
  pre_zero {U V : C} (k : V ⟶ U) : k ≫ (0 : U ⟶ obj) = 0
  pre_add {U V : C} (k : V ⟶ U) (a b : U ⟶ obj) : k ≫ (a + b) = k ≫ a + k ≫ b
  pre_smul {U V : C} (k : V ⟶ U) (r : U ⟶ O.obj) (a : U ⟶ obj) :
    k ≫ (r • a) = (k ≫ r) • (k ≫ a)

attribute [instance] SMod.addMon SMod.mod

def unit (O : Scalars C) : SMod O where
  obj := O.obj
  pre_zero := O.pre_zero
  pre_add := O.pre_add
  pre_smul := O.pre_mul

variable {O : Scalars C}

@[ext] structure SMod.Hom (M N : SMod O) where
  hom : M.obj ⟶ N.obj
  add {U : C} (a b : U ⟶ M.obj) : (a + b) ≫ hom = a ≫ hom + b ≫ hom
  scale {U : C} (r : U ⟶ O.obj) (a : U ⟶ M.obj) : (r • a) ≫ hom = r • (a ≫ hom)

instance : Category (SMod O) where
  Hom := SMod.Hom
  id M := ⟨𝟙 M.obj, by simp, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom,
    by intros; rw [← Category.assoc, f.add, g.add, Category.assoc, Category.assoc],
    by intros; rw [← Category.assoc, f.scale, g.scale, Category.assoc]⟩
  id_comp f := SMod.Hom.ext (Category.id_comp _)
  comp_id f := SMod.Hom.ext (Category.comp_id _)
  assoc f g h := SMod.Hom.ext (Category.assoc _ _ _)

variable [HasFiniteLimits C] (P : C ⥤ Type u) [PreservesFiniteLimits P]
  {A B D U : C}

/-- The product comparison, with values in the ordinary Cartesian product. -/
def comparePair (A B : C) : P.obj (A ⨯ B) ≃ P.obj A × P.obj B :=
  (PreservesLimitPair.iso P A B ≪≫ Types.binaryProductIso _ _).toEquiv

theorem comparePair_apply (t : P.obj (A ⨯ B)) :
    comparePair P A B t = (P.map prod.fst t, P.map prod.snd t) := by
  apply Prod.ext
  · change (((PreservesLimitPair.iso P A B).hom ≫
      (Types.binaryProductIso _ _).hom ≫ ↾Prod.fst) t) = _
    rw [Types.binaryProductIso_hom_comp_fst, PreservesLimitPair.iso_hom,
      prodComparison_fst]
  · change (((PreservesLimitPair.iso P A B).hom ≫
      (Types.binaryProductIso _ _).hom ≫ ↾Prod.snd) t) = _
    rw [Types.binaryProductIso_hom_comp_snd, PreservesLimitPair.iso_hom,
      prodComparison_snd]

theorem samples₂ (a : P.obj A) (b : P.obj B) :
    ∃ (U : C) (t : P.obj U) (f : U ⟶ A) (g : U ⟶ B), P.map f t = a ∧ P.map g t = b := by
  let t := (comparePair P A B).symm (a, b)
  have h : comparePair P A B t = (a, b) := Equiv.apply_symm_apply _ _
  rw [comparePair_apply] at h
  exact ⟨_, t, prod.fst, prod.snd, congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem samples₃ (a : P.obj A) (b : P.obj B) (c : P.obj D) :
    ∃ (U : C) (t : P.obj U) (f : U ⟶ A) (g : U ⟶ B) (h : U ⟶ D),
      P.map f t = a ∧ P.map g t = b ∧ P.map h t = c := by
  obtain ⟨Y, y, f, g, rfl, rfl⟩ := samples₂ P a b
  obtain ⟨X, t, k, h, rfl, rfl⟩ := samples₂ P y c
  exact ⟨_, t, k ≫ f, k ≫ g, h, P.map_comp_apply _ _ _, P.map_comp_apply _ _ _, rfl⟩

def constant (c : ∀ {U : C}, U ⟶ A) : P.obj A :=
  P.map (c (U := ⊤_ C)) ((PreservesTerminal.iso P ≪≫ Types.terminalIso).toEquiv.symm ⟨⟩)

theorem map_const (c : ∀ {U : C}, U ⟶ A)
    (hc : ∀ {U V : C} (k : V ⟶ U), k ≫ c = c) (t : P.obj U) :
    P.map c t = constant P c := by
  let _ := (PreservesTerminal.iso P ≪≫ Types.terminalIso).toEquiv.unique
  unfold constant
  rw [Subsingleton.elim ((PreservesTerminal.iso P ≪≫ Types.terminalIso).toEquiv.symm ⟨⟩)
    (P.map (terminal.from U) t), ← P.map_comp_apply, hc]

def binary (op : ∀ {U : C}, (U ⟶ A) → (U ⟶ B) → (U ⟶ D))
    (a : P.obj A) (b : P.obj B) : P.obj D :=
  P.map (op prod.fst prod.snd) ((comparePair P A B).symm (a, b))

theorem map_binary (op : ∀ {U : C}, (U ⟶ A) → (U ⟶ B) → (U ⟶ D))
    (hop : ∀ {U V : C} (k : V ⟶ U) (f : U ⟶ A) (g : U ⟶ B),
      k ≫ op f g = op (k ≫ f) (k ≫ g)) (t : P.obj U) (f : U ⟶ A) (g : U ⟶ B) :
    P.map (op f g) t = binary P op (P.map f t) (P.map g t) := by
  have h : (comparePair P A B).symm (P.map f t, P.map g t) = P.map (prod.lift f g) t := by
    apply (comparePair P A B).symm_apply_eq.mpr
    rw [comparePair_apply, ← P.map_comp_apply, ← P.map_comp_apply, prod.lift_fst, prod.lift_snd]
  unfold binary
  rw [h, ← P.map_comp_apply, hop, prod.lift_fst, prod.lift_snd]

namespace Scalars

instance (O : Scalars C) : Zero (P.obj O.obj) := ⟨constant P 0⟩
instance (O : Scalars C) : One (P.obj O.obj) := ⟨constant P 1⟩
instance (O : Scalars C) : Add (P.obj O.obj) := ⟨binary P (· + ·)⟩
instance (O : Scalars C) : Mul (P.obj O.obj) := ⟨binary P (· * ·)⟩

theorem eval_zero (O : Scalars C) (t : P.obj U) : P.map (0 : U ⟶ O.obj) t = 0 :=
  map_const P 0 O.pre_zero t

theorem eval_one (O : Scalars C) (t : P.obj U) : P.map (1 : U ⟶ O.obj) t = 1 :=
  map_const P 1 O.pre_one t

theorem eval_add (t : P.obj U) (a b : U ⟶ O.obj) :
    P.map (a + b) t = P.map a t + P.map b t :=
  map_binary P (· + ·) O.pre_add t a b

theorem eval_mul (t : P.obj U) (a b : U ⟶ O.obj) :
    P.map (a * b) t = P.map a t * P.map b t :=
  map_binary P (· * ·) O.pre_mul t a b

instance (O : Scalars C) : CommSemiring (P.obj O.obj) where
  nsmul := nsmulRec
  npow := npowRec
  add_assoc a b c := by
    obtain ⟨U, t, x, y, z, rfl, rfl, rfl⟩ := samples₃ P a b c
    simp only [← eval_add, add_assoc]
  add_comm a b := by
    obtain ⟨U, t, x, y, rfl, rfl⟩ := samples₂ P a b
    rw [← eval_add, add_comm, eval_add]
  zero_add a := by
    have h := eval_add P a (0 : O.obj ⟶ O.obj) (𝟙 _)
    simpa only [zero_add, eval_zero, P.map_id, types_id_apply] using h.symm
  add_zero a := by
    have h := eval_add P a (𝟙 _) (0 : O.obj ⟶ O.obj)
    simpa only [add_zero, eval_zero, P.map_id, types_id_apply] using h.symm
  mul_assoc a b c := by
    obtain ⟨U, t, x, y, z, rfl, rfl, rfl⟩ := samples₃ P a b c
    simp only [← eval_mul, mul_assoc]
  mul_comm a b := by
    obtain ⟨U, t, x, y, rfl, rfl⟩ := samples₂ P a b
    rw [← eval_mul, mul_comm, eval_mul]
  one_mul a := by
    have h := eval_mul P a (1 : O.obj ⟶ O.obj) (𝟙 _)
    simpa only [one_mul, eval_one, P.map_id, types_id_apply] using h.symm
  mul_one a := by
    have h := eval_mul P a (𝟙 _) (1 : O.obj ⟶ O.obj)
    simpa only [mul_one, eval_one, P.map_id, types_id_apply] using h.symm
  zero_mul a := by
    have h := eval_mul P a (0 : O.obj ⟶ O.obj) (𝟙 _)
    simpa only [zero_mul, eval_zero, P.map_id, types_id_apply] using h.symm
  mul_zero a := by
    have h := eval_mul P a (𝟙 _) (0 : O.obj ⟶ O.obj)
    simpa only [mul_zero, eval_zero, P.map_id, types_id_apply] using h.symm
  left_distrib a b c := by
    obtain ⟨U, t, x, y, z, rfl, rfl, rfl⟩ := samples₃ P a b c
    simp only [← eval_add, ← eval_mul, mul_add]
  right_distrib a b c := by
    obtain ⟨U, t, x, y, z, rfl, rfl, rfl⟩ := samples₃ P a b c
    simp only [← eval_add, ← eval_mul, add_mul]

end Scalars

namespace SMod

variable {M N : SMod O}

instance (M : SMod O) : Zero (P.obj M.obj) := ⟨constant P 0⟩
instance (M : SMod O) : Add (P.obj M.obj) := ⟨binary P (· + ·)⟩
instance (M : SMod O) : SMul (P.obj O.obj) (P.obj M.obj) := ⟨binary P (· • ·)⟩

theorem eval_zero (M : SMod O) (t : P.obj U) : P.map (0 : U ⟶ M.obj) t = 0 :=
  map_const P 0 M.pre_zero t

theorem eval_add (t : P.obj U) (a b : U ⟶ M.obj) :
    P.map (a + b) t = P.map a t + P.map b t :=
  map_binary P (· + ·) M.pre_add t a b

theorem eval_smul (t : P.obj U) (r : U ⟶ O.obj) (a : U ⟶ M.obj) :
    P.map (r • a) t = P.map r t • P.map a t :=
  map_binary P (· • ·) M.pre_smul t r a

instance (M : SMod O) : AddCommMonoid (P.obj M.obj) where
  nsmul := nsmulRec
  add_assoc a b c := by
    obtain ⟨U, t, x, y, z, rfl, rfl, rfl⟩ := samples₃ P a b c
    simp only [← eval_add, add_assoc]
  add_comm a b := by
    obtain ⟨U, t, x, y, rfl, rfl⟩ := samples₂ P a b
    rw [← eval_add, add_comm, eval_add]
  zero_add a := by
    have h := eval_add P a (0 : M.obj ⟶ M.obj) (𝟙 _)
    simpa only [zero_add, eval_zero, P.map_id, types_id_apply] using h.symm
  add_zero a := by
    have h := eval_add P a (𝟙 _) (0 : M.obj ⟶ M.obj)
    simpa only [add_zero, eval_zero, P.map_id, types_id_apply] using h.symm

instance (M : SMod O) : Module (P.obj O.obj) (P.obj M.obj) where
  one_smul a := by
    have h := eval_smul P a (1 : M.obj ⟶ O.obj) (𝟙 M.obj)
    simpa only [one_smul, Scalars.eval_one, P.map_id, types_id_apply] using h.symm
  zero_smul a := by
    have h := eval_smul P a (0 : M.obj ⟶ O.obj) (𝟙 M.obj)
    simpa only [zero_smul, Scalars.eval_zero, eval_zero, P.map_id, types_id_apply] using h.symm
  smul_zero a := by
    have h := eval_smul P a (𝟙 O.obj) (0 : O.obj ⟶ M.obj)
    simpa only [smul_zero, eval_zero, P.map_id, types_id_apply] using h.symm
  mul_smul a b c := by
    obtain ⟨U, t, x, y, z, rfl, rfl, rfl⟩ := samples₃ P a b c
    simp only [← Scalars.eval_mul, ← eval_smul, mul_smul]
  smul_add a b c := by
    obtain ⟨U, t, x, y, z, rfl, rfl, rfl⟩ := samples₃ P a b c
    simp only [← eval_add, ← eval_smul, smul_add]
  add_smul a b c := by
    obtain ⟨U, t, x, y, z, rfl, rfl, rfl⟩ := samples₃ P a b c
    simp only [← Scalars.eval_add, ← eval_add, ← eval_smul, add_smul]

/-- Inverse image on a morphism of internal semimodules. -/
def stalkMap (f : M ⟶ N) : P.obj M.obj →ₗ[P.obj O.obj] P.obj N.obj where
  toFun := P.map f.hom
  map_add' a b := by
    obtain ⟨U, t, x, y, rfl, rfl⟩ := samples₂ P a b
    rw [← eval_add, ← P.map_comp_apply, f.add, eval_add, P.map_comp_apply, P.map_comp_apply]
  map_smul' r a := by
    obtain ⟨U, t, x, y, rfl, rfl⟩ := samples₂ P r a
    rw [← eval_smul, ← P.map_comp_apply, f.scale, eval_smul, P.map_comp_apply]
    rfl

end SMod

/-- A geometric point together with a character of the stalk of the scalars. -/
structure Point (O : Scalars C) (R : Type u) [CommSemiring R] where
  inv : C ⥤ Type u
  [lex : PreservesFiniteLimits inv]
  [left : inv.IsLeftAdjoint]
  χ : inv.obj O.obj →+* R

attribute [instance] Point.lex Point.left

end ArithmeticTensor.Topos
