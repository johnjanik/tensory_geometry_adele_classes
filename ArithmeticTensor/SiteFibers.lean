module

public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Recovering morphisms of points from their inverse images

For any small site, first work on presheaves, where the representables
recover the point functor by Yoneda. To pass to sheaves, use that the
fiber inverts the unit of sheafification. No subcanonical hypothesis is
required, in particular for the open-cover dilation site.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.SiteGeometry

open Opposite GrothendieckTopology.Point

variable {C : Type} [SmallCategory C] {J : GrothendieckTopology C}
  {X Y : C} {P Q : Cᵒᵖ ⥤ Type} {p q : J.Point.{0}}

/-- Inverse images of sets, in the covariant convention. -/
def inverseImages (J : GrothendieckTopology C) : J.Point.{0}ᵒᵖ ⥤ Sheaf J Type ⥤ Type where
  obj p := p.unop.sheafFiber
  map f := f.unop.sheafFiber
  map_id _ := Hom.sheafFiber_id _
  map_comp f g := Hom.sheafFiber_comp g.unop f.unop

abbrev germ (p : J.Point.{0}) (P : Cᵒᵖ ⥤ Type) (x : p.fiber.obj X) (a : P.obj (op X)) :=
  p.toPresheafFiber X x P a

theorem change_germ (f : q ⟶ p) (P : Cᵒᵖ ⥤ Type) (x : p.fiber.obj X) (a : P.obj (op X)) :
    f.presheafFiber.app P (germ p P x a) = germ q P (f.hom.app X x) a := by
  rw [Hom.presheafFiber_app]
  exact ConcreteCategory.congr_hom (p.toPresheafFiber_presheafFiberDesc
    (P := P) (fun U y => q.toPresheafFiber U (f.hom.app U y) P) _ X x) a

def readLabel (p : J.Point.{0}) (X : C) :
    p.presheafFiber.obj (yoneda.obj X) ⟶ p.fiber.obj X :=
  p.presheafFiberDesc (P := yoneda.obj X)
    (fun U x => ↾fun f : U ⟶ X => p.fiber.map f x) (by
      intro U V k x
      apply ConcreteCategory.hom_ext
      intro f
      exact p.fiber.map_comp_apply k f x)

theorem readLabel_germ (p : J.Point.{0}) (x : p.fiber.obj Y) (f : Y ⟶ X) :
    readLabel p X (germ p (yoneda.obj X) x f) = p.fiber.map f x :=
  ConcreteCategory.congr_hom (p.toPresheafFiber_presheafFiberDesc
    (P := yoneda.obj X) (fun U y => ↾fun g : U ⟶ X => p.fiber.map g y) _ Y x) f

def labels (p : J.Point.{0}) (X : C) : p.fiber.obj X ≃ p.presheafFiber.obj (yoneda.obj X) where
  toFun x := germ p (yoneda.obj X) x (𝟙 X)
  invFun := readLabel p X
  left_inv x := by rw [readLabel_germ, p.fiber.map_id, types_id_apply]
  right_inv t := by
    obtain ⟨Y, y, f, rfl⟩ := p.toPresheafFiber_jointly_surjective (P := yoneda.obj X) t
    change Y ⟶ X at f
    rw [readLabel_germ]
    exact (p.toPresheafFiber_w_apply f y (yoneda.obj X) (𝟙 X)).symm.trans
      (congrArg (germ p (yoneda.obj X) y) (Category.comp_id f))

theorem germ_label (p : J.Point.{0}) (x : p.fiber.obj Y) (f : Y ⟶ X) :
    germ p (yoneda.obj X) x f = labels p X (p.fiber.map f x) :=
  (labels p X).symm_apply_eq.mp (readLabel_germ p x f)

theorem section_label (p : J.Point.{0}) (x : p.fiber.obj X) (a : P.obj (op X)) :
    p.presheafFiber.map (yonedaEquiv.symm a) (labels p X x) = germ p P x a :=
  (p.toPresheafFiber_naturality_apply (yonedaEquiv.symm a) X x (𝟙 X)).trans
    (congrArg (germ p P x) (yonedaEquiv.apply_symm_apply a))

section Presheaves

variable (η : p.presheafFiber (A := Type) ⟶ q.presheafFiber)

def onLabels (X : C) (x : p.fiber.obj X) : q.fiber.obj X :=
  (labels q X).symm (η.app (yoneda.obj X) (labels p X x))

theorem onLabels_germ (P : Cᵒᵖ ⥤ Type) (x : p.fiber.obj X) (a : P.obj (op X)) :
    η.app P (germ p P x a) = germ q P (onLabels η X x) a := by
  rw [← section_label p x a, η.naturality_apply, ← section_label q (onLabels η X x) a,
    onLabels, Equiv.apply_symm_apply]

def restrict : q ⟶ p where
  hom :=
    { app X := ↾(onLabels η X)
      naturality := by
        intro U V k
        apply ConcreteCategory.hom_ext
        intro x
        change onLabels η V (p.fiber.map k x) = q.fiber.map k (onLabels η U x)
        apply (labels q V).injective
        have he := onLabels_germ η (yoneda.obj V) x k
        rw [germ_label, germ_label] at he
        exact (Equiv.apply_symm_apply _ _).trans he }

theorem restrict_extend (f : q ⟶ p) : restrict (f.presheafFiber (A := Type)) = f := by
  apply hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  apply (labels q U).injective
  exact (Equiv.apply_symm_apply _ _).trans (change_germ f (yoneda.obj U) x (𝟙 U))

theorem extend_restrict : (restrict η).presheafFiber = η := by
  apply NatTrans.ext
  funext S
  apply ConcreteCategory.hom_ext
  intro t
  obtain ⟨U, x, a, rfl⟩ := p.toPresheafFiber_jointly_surjective (P := S) t
  exact (change_germ _ _ _ _).trans (onLabels_germ η S x a).symm

end Presheaves

/-- Extend a map of inverse images by first sheafifying the presheaf. -/
def lift (η : p.sheafFiber (A := Type) ⟶ q.sheafFiber) :
    p.presheafFiber (A := Type) ⟶ q.presheafFiber :=
  (p.presheafToSheafCompSheafFiberIso Type).inv ≫
    Functor.whiskerLeft (presheafToSheaf J Type) η ≫
    (q.presheafToSheafCompSheafFiberIso Type).hom

theorem lift_app (η : p.sheafFiber (A := Type) ⟶ q.sheafFiber) (P : Cᵒᵖ ⥤ Type) :
    (lift η).app P ≫ q.presheafFiber.map (toSheafify J P) =
      p.presheafFiber.map (toSheafify J P) ≫ η.app ((presheafToSheaf J Type).obj P) := by
  let e := q.presheafToSheafCompSheafFiberIso Type
  change (_ ≫ _ ≫ e.hom.app P) ≫ e.inv.app P = _
  rw [Category.assoc, Category.assoc, e.hom_inv_id_app, Category.comp_id]
  rfl

theorem lift_extend (f : q ⟶ p) : lift (f.sheafFiber (A := Type)) = f.presheafFiber := by
  apply NatTrans.ext
  funext P
  apply (cancel_mono (q.presheafFiber.map (toSheafify J P))).mp
  rw [lift_app]
  exact f.presheafFiber.naturality (toSheafify J P)

theorem lift_injective : Function.Injective (lift (p := p) (q := q)) := by
  intro η θ h
  apply NatTrans.ext
  funext S
  let f : S ⟶ (presheafToSheaf J Type).obj S.obj := ObjectProperty.homMk (toSheafify J S.obj)
  have hf : IsIso (q.sheafFiber.map f : _ ⟶ (q.sheafFiber (A := Type)).obj _) :=
    show IsIso (q.presheafFiber.map (toSheafify J S.obj)) from inferInstance
  apply (cancel_mono (q.sheafFiber.map f)).mp
  rw [← η.naturality f, ← θ.naturality f]
  exact (lift_app η S.obj).symm.trans (by rw [h, lift_app]; rfl)

def inverseImagesFullyFaithful (J : GrothendieckTopology C) :
    (inverseImages J).FullyFaithful where
  preimage f := (restrict (lift f)).op
  map_preimage f := lift_injective ((lift_extend _).trans (extend_restrict (lift f)))
  preimage_map f := Quiver.Hom.unop_inj
    ((congrArg restrict (lift_extend f.unop)).trans (restrict_extend f.unop))

end ArithmeticTensor.SiteGeometry
