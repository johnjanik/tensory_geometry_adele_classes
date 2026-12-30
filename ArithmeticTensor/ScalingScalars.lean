module

public import ArithmeticTensor.ScalingFunctions
public import ArithmeticTensor.ToposReconstruction
public import Mathlib.Algebra.Ring.TransferInstance

/-!
# The structure semiring of the Scaling Site

A compatible family on a covering sieve has a unique value at every
point of the open, read off from any covering inclusion there. For
arbitrary dilations one shrinks to the preimage of that inclusion.
This proves descent and constructs the internal semiring.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite

namespace Descent

variable {U V W : Domain} {S : Sieve U} (a : S.functor ⟶ presheaf)

def part (f : V ⟶ U) (hf : S f) : functions V := a.app (op V) ⟨f, hf⟩

theorem compatible (f : V ⟶ U) (hf : S f) (k : W ⟶ V) :
    part a (k ≫ f) (S.downward_closed hf k) = pull k (part a f hf) :=
  a.naturality_apply k.op ⟨f, hf⟩

theorem agree (f : V ⟶ U) (hf : S f) (x : V.opens)
    (i : W ⟶ U) (hi : S i) (h1 : i.n = 1) (hx : (f.act x).val ∈ W.opens) :
    (part a f hf).val x = (part a i hi).val ⟨(f.act x).val, hx⟩ := by
  let D := meet V (pre f.n W)
  let k : D ⟶ V := inc inf_le_left
  let l : D ⟶ W := ⟨f.n, fun _ h => h.2⟩
  let y : D.opens := ⟨x.val, x.property, hx⟩
  have e : k ≫ f = l ≫ i := by
    apply Hom.ext
    change f.n * 1 = i.n * f.n
    rw [h1, one_mul, mul_one]
  have he : pull k (part a f hf) = pull l (part a i hi) := by
    rw [← compatible, ← compatible]
    exact congrArg (a.app (op D)) (Subtype.ext e)
  have hk : k.act y = x := Subtype.ext (dil_one _)
  exact (congrArg (part a f hf).val hk.symm).trans
    (congrArg (fun s : functions D => s.val y) he)

variable (hS : S ∈ topology U)
include hS in
theorem value_exists (t : U.opens) :
    ∃ b : TropicalReal, ∀ (V : Domain) (f : V ⟶ U) (hf : S f) (x : V.opens),
      f.act x = t → (part a f hf).val x = b := by
  obtain ⟨W, i, hi, h1, ht⟩ := hS _ t.property
  refine ⟨(part a i hi).val ⟨t.val, ht⟩, ?_⟩
  rintro V f hf x rfl
  exact agree a f hf x i hi h1 ht

def value (t : U.opens) : TropicalReal := (value_exists a hS t).choose

theorem value_act (f : V ⟶ U) (hf : S f) (x : V.opens) :
    value a hS (f.act x) = (part a f hf).val x :=
  ((value_exists a hS (f.act x)).choose_spec V f hf x rfl).symm

theorem value_inc (i : W ⟶ U) (hi : S i) (h1 : i.n = 1)
    (t : U.opens) (ht : t.val ∈ W.opens) :
    value a hS t = (part a i hi).val ⟨t.val, ht⟩ := by
  have he : i.act ⟨t.val, ht⟩ = t := by
    apply Subtype.ext
    change dil i.n t.val = t.val
    rw [h1, dil_one]
  exact ((value_exists a hS t).choose_spec W i hi _ he).symm

def glue : functions U := ⟨value a hS, by
  intro x
  obtain ⟨W, i, hi, h1, hx⟩ := hS _ x.property
  obtain ⟨V, g, hv, hg, he⟩ := (part a i hi).property ⟨x.val, hx⟩
  exact ⟨meet W V, g, ⟨hx, hv⟩, hg, fun y hy =>
    (value_inc a hS i hi h1 y hy.1).trans (he ⟨y.val, hy.1⟩ hy.2)⟩⟩

theorem glue_restrict : S.functorInclusion ≫ yonedaEquiv.symm
    (show presheaf.obj (op U) from glue a hS) = a := by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  rintro ⟨f, hf⟩
  apply Subtype.ext
  funext x
  exact value_act a hS f hf x

theorem unique (b : yoneda.obj U ⟶ presheaf) (hb : S.functorInclusion ≫ b = a) :
    b = yonedaEquiv.symm (show presheaf.obj (op U) from glue a hS) := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  funext x
  obtain ⟨W, i, hi, h1, hx⟩ := hS _ x.property
  let y : W.opens := ⟨x.val, hx⟩
  have he : i.act y = x := by
    apply Subtype.ext
    change dil i.n x.val = x.val
    rw [h1, dil_one]
  have h : pull i (yonedaEquiv b) = part a i hi := by
    subst a
    exact b.naturality_apply i.op (𝟙 U) |>.symm.trans
      (congrArg (b.app (op W)) (Category.comp_id i))
  exact (congrArg (yonedaEquiv b).val he.symm).trans
    ((congrArg (fun s : functions W => s.val y) h).trans (value_inc a hS i hi h1 x hx).symm)

end Descent

theorem isSheaf : Presheaf.IsSheaf topology presheaf := by
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  intro U S hS
  apply Presieve.isSheafFor_iff_yonedaSheafCondition.mpr
  intro a
  exact ⟨_, Descent.glue_restrict a hS, Descent.unique a hS⟩

def structureSheaf : Sets := ⟨presheaf, isSheaf⟩

def sections (P : Sets) : Subsemiring (∀ U, P.obj.obj U → functions U.unop) where
  carrier := {s | ∀ {U V} (f : U ⟶ V) (x : P.obj.obj U),
    s V (P.obj.map f x) = pull f.unop (s U x)}
  zero_mem' := fun _ _ => (map_zero _).symm
  one_mem' := fun _ _ => (map_one _).symm
  add_mem' {s t} hs ht := by
    intro U V f x
    exact (congrArg₂ (· + ·) (hs f x) (ht f x)).trans (map_add _ _ _).symm
  mul_mem' {s t} hs ht := by
    intro U V f x
    exact (congrArg₂ (· * ·) (hs f x) (ht f x)).trans (map_mul _ _ _).symm

def sectionsEquiv (P : Sets) : (P ⟶ structureSheaf) ≃ sections P where
  toFun g := ⟨fun U x => g.hom.app U x, fun f x => g.hom.naturality_apply f x⟩
  invFun s := ObjectProperty.homMk {
    app := fun U => ↾(s.val U)
    naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ (s.property f) }
  left_inv _ := rfl
  right_inv _ := rfl

def scalars : Topos.Scalars Sets where
  obj := structureSheaf
  ring P := (sectionsEquiv P).commSemiring
  pre_zero _ := rfl
  pre_one _ := rfl
  pre_add _ _ _ := rfl
  pre_mul _ _ _ := rfl

end ArithmeticTensor.ScalingSite
