module

public import ArithmeticTensor.ScalingEvaluation

/-!
# Tensor symmetries of the canonical Scaling Site points (page 5)

Location is preserved by every map of geometric points. For the
characters given by evaluating sections, the scalar compatibility
condition in reconstruction therefore holds automatically.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite

open ArithmeticSite (OrderedRankOne)
open SiteGeometry

namespace Model

variable (A B : Model)

def arrowEquiv : A.valued.Arrow B.valued ≃ (A.inverseImage ≅ B.inverseImage) where
  toFun a := a.val
  invFun e := ⟨e, character_natural e.hom⟩
  left_inv _ := rfl
  right_inv _ := rfl

def reconstruction : A.valued.TensorIso B.valued ≃ (A.inverseImage ≅ B.inverseImage) :=
  (Topos.tropicalReconstruction A.valued B.valued).trans (A.arrowEquiv B)

abbrev evaluated : Topos.Point.FiberPoint scalars TropicalReal := ⟨A.valued⟩

/-- Scalar compatibility imposes no further restriction on automorphisms. -/
def valuedAut : Aut A.valued ≃* Aut A.inverseImage where
  toFun a := .of (A.arrowEquiv A a.asIso.hom)
  invFun a := .of ((Groupoid.isoEquivHom A.valued A.valued).symm
    ((A.arrowEquiv A).symm a.asIso))
  left_inv _ := Aut.ext (Iso.ext rfl)
  right_inv _ := Aut.ext rfl
  map_mul' _ _ := Aut.ext rfl

/-- Composition is the usual composition of tensor natural isomorphisms. -/
def tensorAut : Aut A.evaluated ≃* Aut A.inverseImage :=
  let e := Topos.Point.reconstructionEquivalence scalars TropicalReal MaxTropical.add_self
  (e.fullyFaithfulFunctor.autMulEquivOfFullyFaithful A.valued).symm.trans A.valuedAut

end Model

namespace Embedded

variable (S T : Embedded)

theorem character_germ {U : Domain} (x : S.model.fiber.obj U) (s : functions U) :
    S.model.character (germ S.model.point scalars.obj.obj (X := U) x s) =
      s.val ⟨(S.fiberEquiv U x).val, (S.fiberEquiv U x).property.2.2⟩ :=
  S.model.character_germ x s

theorem tensorIso_iff : Nonempty (S.model.valued.TensorIso T.model.valued) ↔ S = T :=
  (S.model.reconstruction T.model).nonempty_congr.trans (S.inverseImageIso_iff T)

theorem tensorAut : Subsingleton (Aut S.model.evaluated) := by
  let _ := S.inverseImageAut
  exact S.model.tensorAut.injective.subsingleton

end Embedded

namespace Zero

variable (H K : OrderedRankOne)

/-- The character at the origin reads the value at zero independently
of the positive label. In particular it forgets the outgoing slope. -/
theorem character_germ {U : Domain} (x : (model H).fiber.obj U) (s : functions U) :
    (model H).character (germ (model H).point scalars.obj.obj (X := U) x s) =
      s.val ⟨0, x.property⟩ :=
  (model H).character_germ x s

def tensorIso : (model H).valued.TensorIso (model K).valued ≃ (H.obj ≃+o K.obj) :=
  ((model H).reconstruction (model K)).trans (inverseImageIso H K).symm

def tensorAut : Aut (model H).evaluated ≃* Aut H :=
  (model H).tensorAut.trans (inverseImageAut H)

end Zero

theorem no_mixed_tensorIso (H : OrderedRankOne) (S : Embedded) :
    IsEmpty ((Zero.model H).valued.TensorIso S.model.valued) :=
  ⟨fun e => (Geometric.no_from_zero H S).false (((Zero.model H).reconstruction S.model e).hom)⟩

end ArithmeticTensor.ScalingSite
