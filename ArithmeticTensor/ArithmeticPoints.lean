module

public import ArithmeticTensor.ArithmeticMorphisms

/-!
# Classification of Arithmetic Site points (pages 4–5)

Mathlib uses the SGA convention that a morphism of points is a natural
transformation of site fibers in the opposite direction. Thus ordered
embeddings correspond covariantly to arrows of the opposite category.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ArithmeticSite

open Opposite
open GrothendieckTopology.Point

/-- Coordinates identify the fiber of every point with a positive cone.
The element u fixes a normalization in ℚ. -/
def coordinateIso (p : SitePoint) (u : p.fiber.obj base) :
    p.fiber ≅ ((pointFlat p).model u).cone :=
  NatIso.ofComponents
    (fun X => by
      obtain rfl : X = base := Subsingleton.elim _ _
      exact ((pointFlat p).positiveEquiv u).toIso)
    (by
      intro X Y n
      obtain rfl : X = base := Subsingleton.elim _ _
      obtain rfl : Y = base := Subsingleton.elim _ _
      apply ConcreteCategory.hom_ext
      intro x
      exact (pointFlat p).positive_act u n x)

/-- An isomorphism of the underlying flat functors identifies the two points. -/
def pointIso {p q : SitePoint} (e : p.fiber ≅ q.fiber) : q ≅ p where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := hom_ext e.inv_hom_id
  inv_hom_id := hom_ext e.hom_inv_id

theorem exists_rankGroup (p : SitePoint) : ∃ H : RankGroup, Nonempty (H.point ≅ p) := by
  obtain ⟨u⟩ := (pointFlat p).inhabited
  exact ⟨(pointFlat p).model u, ⟨pointIso (coordinateIso p u)⟩⟩

/-- Take the positive cone and let each positive integer act by dilation. -/
def points : RankGroup ⥤ SitePointᵒᵖ where
  obj H := op H.point
  map {H K} f := (show K.point ⟶ H.point from ⟨RankGroup.coneMap f⟩).op
  map_id H := by
    apply Quiver.Hom.unop_inj
    apply hom_ext
    rfl
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply hom_ext
    rfl

instance : points.Faithful where
  map_injective {H K} _ _ e :=
    RankGroup.coneMap_injective
      (congrArg (fun t : op H.point ⟶ op K.point => t.unop.hom) e)

instance : points.Full where
  map_surjective {H K} f := by
    obtain ⟨g, hg⟩ := RankGroup.coneMap_surjective (H := H) (K := K) f.unop.hom
    exact ⟨g, Quiver.Hom.unop_inj (hom_ext hg)⟩

instance : points.EssSurj where
  mem_essImage p := by
    obtain ⟨H, ⟨e⟩⟩ := exists_rankGroup p.unop
    exact ⟨H, ⟨e.symm.op⟩⟩

instance : points.IsEquivalence := {}

/-- The classification on objects and all morphisms. -/
def classification : RankGroup ≌ SitePointᵒᵖ := points.asEquivalence

/-- The isomorphism version, oriented as maps of inverse images. -/
def pointIsoEquiv (H K : RankGroup) : (H.carrier ≃+o K.carrier) ≃ (K.point ≅ H.point) :=
  (RankGroup.orderIsoEquiv H K).trans
    ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful points).isoEquiv.trans
      { toFun := fun e => e.unop
        invFun := fun e => e.op
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })

theorem pointIsoEquiv_apply {H K : RankGroup} (e : H.carrier ≃+o K.carrier)
    (x : H.Positive) :
    RankGroup.Positive.elem ((pointIsoEquiv H K e).hom.hom.app base x) = e x.elem := rfl

end ArithmeticTensor.ArithmeticSite
