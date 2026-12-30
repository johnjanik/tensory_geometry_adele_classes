module

public import ArithmeticTensor.ArithmeticPoints
public import ArithmeticTensor.ToposReconstruction

/-!
# Seeing the classification on all sheaves of sets

Use the representable sheaves to restrict a natural transformation of
inverse images to the site. The sections of any sheaf provide the arrows
out of representables that determine every component of the transformation.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ArithmeticSite

open Opposite GrothendieckTopology.Point

variable {X Y : Base} {P Q : Sets} {p q : SitePoint}

/-- Inverse images on the whole presheaf topos, with Mathlib's point variance. -/
def inverseImages : SitePointᵒᵖ ⥤ Sets ⥤ Type where
  obj p := p.unop.sheafFiber
  map f := f.unop.sheafFiber
  map_id _ := Hom.sheafFiber_id _
  map_comp f g := Hom.sheafFiber_comp g.unop f.unop

abbrev stalk (p : SitePoint) (P : Sets) := (p.sheafFiber (A := Type)).obj P

/-- The class of a section at a specified element of the flat functor. -/
def germ (p : SitePoint) (P : Sets) (x : p.fiber.obj X) (a : P.obj.obj (op X)) :
    stalk p P := p.toPresheafFiber X x P.obj a

theorem germ_res (p : SitePoint) (P : Sets) (f : X ⟶ Y)
    (x : p.fiber.obj X) (a : P.obj.obj (op Y)) :
    germ p P x (P.obj.map f.op a) = germ p P (p.fiber.map f x) a :=
  p.toPresheafFiber_w_apply f x P.obj a

theorem germ_map (p : SitePoint) (f : P ⟶ Q) (x : p.fiber.obj X) (a : P.obj.obj (op X)) :
    p.sheafFiber.map f (germ p P x a) = germ p Q x (f.hom.app (op X) a) :=
  p.toPresheafFiber_naturality_apply f.hom X x a

theorem germ_cases (t : stalk p P) :
    ∃ (X : Base) (x : p.fiber.obj X) (a : P.obj.obj (op X)), germ p P x a = t := by
  have h := p.toPresheafFiber_jointly_surjective (A := Type) (P := P.obj) t
  exact h

theorem germ_cases₂ (s t : stalk p P) :
    ∃ (X : Base) (x : p.fiber.obj X) (a b : P.obj.obj (op X)),
      germ p P x a = s ∧ germ p P x b = t := by
  have h := p.toPresheafFiber_jointly_surjective₂ (A := Type) (P := P.obj) s t
  exact h

theorem change_germ (f : q ⟶ p) (P : Sets) (x : p.fiber.obj X) (a : P.obj.obj (op X)) :
    (f.sheafFiber.app P) (germ p P x a) = germ q P (f.hom.app X x) a := by
  change (f.presheafFiber.app P.obj) (p.toPresheafFiber X x P.obj a) = _
  rw [Hom.presheafFiber_app]
  exact ConcreteCategory.congr_hom (p.toPresheafFiber_presheafFiberDesc
    (P := P.obj) (fun U y => q.toPresheafFiber U (f.hom.app U y) P.obj) _ X x) a

def represent (X : Base) : Sets := ⟨yoneda.obj X, Presheaf.isSheaf_bot _⟩

def sectionMap (a : P.obj.obj (op X)) : represent X ⟶ P :=
  ObjectProperty.homMk (yonedaEquiv.symm a)

theorem sectionMap_id (a : P.obj.obj (op X)) :
    (sectionMap (P := P) a).hom.app (op X) (𝟙 X) = a :=
  yonedaEquiv.apply_symm_apply a

def readLabel (p : SitePoint) (X : Base) : stalk p (represent X) ⟶ p.fiber.obj X :=
  p.presheafFiberDesc (P := yoneda.obj X)
    (fun U x => ↾fun f : U ⟶ X => p.fiber.map f x) (by
      intro U V k x
      apply ConcreteCategory.hom_ext
      intro f
      exact p.fiber.map_comp_apply k f x)

theorem readLabel_germ (p : SitePoint) (x : p.fiber.obj Y) (f : Y ⟶ X) :
    readLabel p X (germ p (represent X) x f) = p.fiber.map f x := by
  unfold readLabel
  exact ConcreteCategory.congr_hom (p.toPresheafFiber_presheafFiberDesc
    (P := yoneda.obj X) (fun U y => ↾fun g : U ⟶ X => p.fiber.map g y) _ Y x) f

/-- Evaluation of a representable sheaf recovers exactly the original set. -/
def labels (p : SitePoint) (X : Base) : p.fiber.obj X ≃ stalk p (represent X) where
  toFun x := germ p (represent X) x (𝟙 X)
  invFun := readLabel p X
  left_inv x := by rw [readLabel_germ, p.fiber.map_id, types_id_apply]
  right_inv t := by
    obtain ⟨Y, y, f, rfl⟩ := germ_cases t
    change Y ⟶ X at f
    rw [readLabel_germ]
    exact (germ_res p (represent X) f y (𝟙 X)).symm.trans
      (congrArg (germ p (represent X) y) (Category.comp_id f))

theorem germ_label (p : SitePoint) (x : p.fiber.obj Y) (f : Y ⟶ X) :
    germ p (represent X) x f = labels p X (p.fiber.map f x) :=
  (labels p X).symm_apply_eq.mp (readLabel_germ p x f)

theorem section_label (p : SitePoint) (x : p.fiber.obj X) (a : P.obj.obj (op X)) :
    p.sheafFiber.map (sectionMap (P := P) a) (labels p X x) = germ p P x a :=
  (germ_map p (sectionMap (P := P) a) x (𝟙 X)).trans
    (congrArg (germ p P x) (sectionMap_id a))

variable (η : p.sheafFiber (A := Type) ⟶ q.sheafFiber)

def onLabels (X : Base) (x : p.fiber.obj X) : q.fiber.obj X :=
  (labels q X).symm (η.app (represent X) (labels p X x))

/-- Every component is determined by its value on the representable. -/
theorem onLabels_germ (P : Sets) (x : p.fiber.obj X) (a : P.obj.obj (op X)) :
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
        have he := onLabels_germ η (represent V) x k
        rw [germ_label, germ_label] at he
        exact (Equiv.apply_symm_apply _ _).trans he }

theorem restrict_extend (f : q ⟶ p) : restrict (f.sheafFiber (A := Type)) = f := by
  apply hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  apply (labels q U).injective
  exact (Equiv.apply_symm_apply _ _).trans (change_germ f (represent U) x (𝟙 U))

theorem extend_restrict : (restrict η).sheafFiber = η := by
  apply NatTrans.ext
  funext S
  apply ConcreteCategory.hom_ext
  intro t
  obtain ⟨U, x, a, rfl⟩ := germ_cases (p := p) (P := S) t
  exact (change_germ _ _ _ _).trans (onLabels_germ η S x a).symm

def inverseImagesFullyFaithful : inverseImages.FullyFaithful where
  preimage f := (restrict f).op
  map_preimage f := extend_restrict f
  preimage_map f := Quiver.Hom.unop_inj (restrict_extend f.unop)

/-- The full and faithful embedding into inverse image functors on all sets. -/
def fibersFullyFaithful : (points ⋙ inverseImages).FullyFaithful :=
  (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful points).comp inverseImagesFullyFaithful

/-- Ordered additive isomorphisms are precisely the natural isomorphisms
of the geometric inverse images, in the direction of page 5. -/
def inverseImageIso (H K : RankGroup) : (H.carrier ≃+o K.carrier) ≃
    (H.point.sheafFiber (A := Type) ≅ K.point.sheafFiber) :=
  (RankGroup.orderIsoEquiv H K).trans fibersFullyFaithful.isoEquiv

theorem inverseImageIso_germ {H K : RankGroup} (e : H.carrier ≃+o K.carrier)
    (P : Sets) (x : H.Positive) (a : P.obj.obj (op base)) :
    (inverseImageIso H K e).hom.app P (germ H.point P (X := base) x a) =
      germ K.point P (X := base) ((RankGroup.ofOrderIso e).hom.onCone x) a :=
  change_germ (pointIsoEquiv H K e).hom P x a

end ArithmeticTensor.ArithmeticSite
