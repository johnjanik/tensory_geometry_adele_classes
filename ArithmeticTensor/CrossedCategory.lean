module

public import ArithmeticTensor.CrossedCorrespondence
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.EqToHom

/-!
# The category of Hilbert space representations on page 2

The arrows are bounded complex-linear intertwiners. The integrated
functor leaves the Hilbert space and every intertwining operator
unchanged. Its equivalence uses nondegeneracy on both sides.
-/

@[expose] public section

open scoped ZeroAtInfty ENNReal
noncomputable section
universe u v

namespace ArithmeticTensor.Crossed

variable (G : Type u) (X : Type v) [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

open CategoryTheory

structure Hilbert where
  space : Type u
  [normed : NormedAddCommGroup space]
  [inner : InnerProductSpace ℂ space]
  [complete : CompleteSpace space]

attribute [instance] Hilbert.normed Hilbert.inner Hilbert.complete

/-- The category of nondegenerate covariant pairs. -/
structure Covariant where
  H : Hilbert.{u}
  pair : Pair G X H.space
  nondegenerate : Nondegenerate pair.π

/-- The category of nondegenerate representations of the completed algebra. -/
structure Representation where
  H : Hilbert.{u}
  ρ : Rep G X H.space
  nondegenerate : Nondegenerate ρ

instance : Category (Covariant G X) where
  Hom P Q := {T : P.H.space →L[ℂ] Q.H.space // P.pair.Intertwines Q.pair T}
  id P := ⟨ContinuousLinearMap.id ℂ _, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  comp T S := ⟨S.val.comp T.val, by
    constructor
    · intro f x
      rw [ContinuousLinearMap.comp_apply, T.property.1, S.property.1]
      rfl
    · intro g x
      rw [ContinuousLinearMap.comp_apply, T.property.2, S.property.2]
      rfl⟩
  id_comp _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  comp_id _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  assoc _ _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)

instance : Category (Representation G X) where
  Hom P Q := {T : P.H.space →L[ℂ] Q.H.space // Rep.Intertwines P.ρ Q.ρ T}
  id P := ⟨ContinuousLinearMap.id ℂ _, fun _ _ => rfl⟩
  comp T S := ⟨S.val.comp T.val, by
    intro a x
    rw [ContinuousLinearMap.comp_apply, T.property, S.property]
    rfl⟩
  id_comp _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  comp_id _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)
  assoc _ _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)

def integrate : Covariant G X ⥤ Representation G X where
  obj P := ⟨P.H, P.pair.integrated, P.pair.integrated_nondegenerate.mpr P.nondegenerate⟩
  map T := ⟨T.val, T.property.integrated⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (integrate G X).Faithful where
  map_injective {P Q} {_ _} h :=
    Subtype.ext (congrArg (fun t : (integrate G X).obj P ⟶ (integrate G X).obj Q => t.val) h)

instance : (integrate G X).Full where
  map_surjective {P _} T :=
    ⟨⟨T.val, (intertwines_iff P.nondegenerate).mpr T.property⟩, rfl⟩

instance : (integrate G X).EssSurj where
  mem_essImage Q := by
    let P := (correspondence G X Q.H.space).symm ⟨Q.ρ, Q.nondegenerate⟩
    refine ⟨⟨Q.H, P.val, P.property⟩, ⟨eqToIso ?_⟩⟩
    have e := (correspondence G X Q.H.space).apply_symm_apply ⟨Q.ρ, Q.nondegenerate⟩
    exact congrArg (fun r : {ρ : Rep G X Q.H.space // Nondegenerate ρ} =>
      (⟨Q.H, r.val, r.property⟩ : Representation G X)) e

instance : (integrate G X).IsEquivalence where

/-- Integration is an equivalence of the two analytic representation categories. -/
def representationEquivalence : Covariant G X ≌ Representation G X :=
  (integrate G X).asEquivalence

end ArithmeticTensor.Crossed
