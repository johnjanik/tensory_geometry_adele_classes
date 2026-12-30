module

public import ArithmeticTensor.ScalingSlopeData
public import ArithmeticTensor.ScalingValued
public import ArithmeticTensor.ScalingZeroStalk

/-!
# The two Scaling Site stalks for arbitrary geometric points

Transport the model calculations along an isomorphism of inverse images.
The semiring identification works at every geometric point. For a point
over the tropical base it also identifies the specified character.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite

open ArithmeticSite (OrderedRankOne)

def scalarIso {P Q : Sets ⥤ Type} [PreservesFiniteLimits P] [PreservesFiniteLimits Q]
    (e : P ≅ Q) : P.obj scalars.obj ≃+* Q.obj scalars.obj where
  toFun := e.hom.app scalars.obj
  invFun := e.inv.app scalars.obj
  left_inv := (e.app scalars.obj).hom_inv_id_apply
  right_inv := (e.app scalars.obj).inv_hom_id_apply
  map_add' := map_add (scalars.map e.hom)
  map_mul' := map_mul (scalars.map e.hom)

namespace Geometric

variable {P : Sets ⥤ Type} [PreservesFiniteLimits P]

def embeddedStalk (S : Embedded) (e : S.inverseImage ≅ P) :
    P.obj scalars.obj ≃+* slopeGerms S.val :=
  (scalarIso e).symm.trans S.stalkEquiv

def zeroStalk (H : OrderedRankOne) (e : Zero.inverseImage H ≅ P) :
    P.obj scalars.obj ≃+* MaxPlus (ℝ ×ₗ H.obj) :=
  (scalarIso e).symm.trans (Zero.stalkEquiv H)

/-- The group appearing in the stalk is the one classifying the point. -/
theorem stalk_cases (P : Sets ⥤ Type) [P.IsLeftAdjoint] [PreservesFiniteLimits P] :
    (∃ S : Embedded, Nonempty (S.inverseImage ≅ P) ∧
      Nonempty (P.obj scalars.obj ≃+* slopeGerms S.val)) ∨
    (∃ H : OrderedRankOne, Nonempty (Zero.inverseImage H ≅ P) ∧
      Nonempty (P.obj scalars.obj ≃+* MaxPlus (ℝ ×ₗ H.obj))) := by
  rcases cases P with ⟨H, ⟨e⟩⟩ | ⟨S, ⟨e⟩⟩
  · exact Or.inr ⟨H, ⟨e⟩, ⟨zeroStalk H e⟩⟩
  · exact Or.inl ⟨S, ⟨e⟩, ⟨embeddedStalk S e⟩⟩

end Geometric

namespace Valued

variable (p : Valued)

theorem character_transport (A : Model) (e : A.inverseImage ≅ p.obj.inv)
    (s : p.obj.inv.obj scalars.obj) :
    A.character ((scalarIso e).symm s) = p.obj.χ s :=
  (compatible A p e (e.inv.app scalars.obj s)).symm.trans
    (congrArg p.obj.χ ((e.app scalars.obj).inv_hom_id_apply s))

/-- Page 4, including the character in each case and the image of tropical zero. -/
theorem stalk_cases :
    (∃ (S : Embedded) (e : S.inverseImage ≅ p.obj.inv),
      ∀ s, atOne S.val (Geometric.embeddedStalk S e s) = p.obj.χ s) ∨
    (∃ (H : OrderedRankOne) (e : Zero.inverseImage H ≅ p.obj.inv),
      ∀ s, LexScalar.project H.obj (Geometric.zeroStalk H e s) = p.obj.χ s) := by
  rcases Geometric.cases p.obj.inv with ⟨H, ⟨e⟩⟩ | ⟨S, ⟨e⟩⟩
  · exact Or.inr ⟨H, e, fun s =>
      (Zero.project_stalkEquiv H ((scalarIso e).symm s)).trans
        (character_transport p (Zero.model H) e s)⟩
  · exact Or.inl ⟨S, e, fun s =>
      (S.atOne_stalkEquiv ((scalarIso e).symm s)).trans
        (character_transport p S.model e s)⟩

end Valued
end ArithmeticTensor.ScalingSite
