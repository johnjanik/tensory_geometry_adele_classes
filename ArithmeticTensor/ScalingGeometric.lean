module

public import ArithmeticTensor.ScalingPoints
public import ArithmeticTensor.SiteGeometric

/-!
# Geometric points of the Scaling Site

The disjoint sum of the category of ordered rank-one groups and the
poset of embedded rank-one real subgroups classifies all left exact
left adjoints from sheaves to sets. Morphisms are natural transformations
on the entire topos of sheaves of sets.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ScalingSite

open ArithmeticSite (OrderedRankOne)
open Opposite Limits SiteGeometry

abbrev Embedded.inverseImage (S : Embedded) : Sets ⥤ Type :=
  S.model.point.sheafFiber

abbrev Zero.inverseImage (H : OrderedRankOne) : Sets ⥤ Type :=
  (model H).point.sheafFiber

namespace Geometric

/-- The classification without a chosen site presentation of the point. -/
def classification : (OrderedRankOne ⊕ Embedded) ≌ InverseImage topology :=
  siteClassification.trans (equivalence topology)

theorem cases (P : Sets ⥤ Type) [P.IsLeftAdjoint] [PreservesFiniteLimits P] :
    (∃ H : OrderedRankOne, Nonempty (Zero.inverseImage H ≅ P)) ∨
      ∃ S : Embedded, Nonempty (S.inverseImage ≅ P) := by
  let Q : InverseImage topology := ⟨P, inferInstance, inferInstance⟩
  have e := classification.counitIso.app Q
  change classification.functor.obj (classification.inverse.obj Q) ≅ Q at e
  generalize classification.inverse.obj Q = A at e
  cases A with
  | inl H => exact Or.inl ⟨H, ⟨(isInverseImage topology).ι.mapIso e⟩⟩
  | inr S => exact Or.inr ⟨S, ⟨(isInverseImage topology).ι.mapIso e⟩⟩

theorem no_from_zero (H : OrderedRankOne) (S : Embedded) :
    IsEmpty (Zero.inverseImage H ⟶ S.inverseImage) := by
  let e := (Functor.FullyFaithful.ofFullyFaithful Model.points).comp
    (inverseImagesFullyFaithful topology)
  exact ⟨fun f => ScalingSite.no_from_zero H S (e.preimage (X := Zero.model H) (Y := S.model) f)⟩

theorem no_to_zero (S : Embedded) (H : OrderedRankOne) :
    IsEmpty (S.inverseImage ⟶ Zero.inverseImage H) := by
  let e := (Functor.FullyFaithful.ofFullyFaithful Model.points).comp
    (inverseImagesFullyFaithful topology)
  exact ⟨fun f => ScalingSite.no_to_zero S H (e.preimage (X := S.model) (Y := Zero.model H) f)⟩

end Geometric

namespace Embedded

def fullyFaithful : ((positivePoints ⋙ Model.points) ⋙ inverseImages topology).FullyFaithful :=
  (Functor.FullyFaithful.ofFullyFaithful _).comp (inverseImagesFullyFaithful topology)

variable (S T : Embedded)

/-- Natural transformations correspond to literal inclusions of subgroups. -/
def inverseImageHom : (S ⟶ T) ≃ (S.inverseImage ⟶ T.inverseImage) :=
  fullyFaithful.homEquiv

theorem inverseImageHom_iff : Nonempty (S.inverseImage ⟶ T.inverseImage) ↔ S.val ≤ T.val :=
  ⟨fun ⟨f⟩ => leOfHom ((S.inverseImageHom T).symm f),
    fun h => ⟨S.inverseImageHom T (homOfLE h)⟩⟩

theorem inverseImageIso_iff : Nonempty (S.inverseImage ≅ T.inverseImage) ↔ S = T := by
  constructor
  · rintro ⟨e⟩
    exact Subtype.ext (le_antisymm ((S.inverseImageHom_iff T).mp ⟨e.hom⟩)
      ((T.inverseImageHom_iff S).mp ⟨e.inv⟩))
  · rintro rfl
    exact ⟨Iso.refl _⟩

theorem inverseImageAut : Subsingleton (Aut S.inverseImage) := by
  have h : Subsingleton (S.inverseImage ⟶ S.inverseImage) :=
    (S.inverseImageHom S).symm.injective.subsingleton
  exact ⟨fun _ _ => Aut.ext (Iso.ext (h.elim _ _))⟩

end Embedded

namespace Zero

def fullyFaithful : ((zeroPoints ⋙ Model.points) ⋙ inverseImages topology).FullyFaithful :=
  (Functor.FullyFaithful.ofFullyFaithful _).comp (inverseImagesFullyFaithful topology)

variable (H K : OrderedRankOne)

def inverseImageHom : (H ⟶ K) ≃ (inverseImage H ⟶ inverseImage K) :=
  fullyFaithful.homEquiv

def inverseImageIso : (H.obj ≃+o K.obj) ≃ (inverseImage H ≅ inverseImage K) :=
  (orderIsoEquiv H K).trans fullyFaithful.isoEquiv

/-- Composition of natural automorphisms agrees with composition of
ordered group automorphisms. -/
def inverseImageAut : Aut (inverseImage H) ≃* Aut H :=
  (fullyFaithful.autMulEquivOfFullyFaithful H).symm

theorem inverseImageHom_germ (f : H ⟶ K) (P : Sets) {U : Domain}
    (x : (model H).fiber.obj U) (a : P.obj.obj (op U)) :
    (inverseImageHom H K f).app P (germ (model H).point P.obj x a) =
      germ (model K).point P.obj ((siteMap H K f).app U x) a :=
  change_germ ((zeroPoints ⋙ Model.points).map f).unop P.obj x a

end Zero
end ArithmeticTensor.ScalingSite
