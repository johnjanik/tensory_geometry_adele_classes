module

public import ArithmeticTensor.ScalingCharacters
public import ArithmeticTensor.PointScalarMap
public import Mathlib.CategoryTheory.Core

/-!
# Scaling Site points over the tropical base

The requirement that a character fix tropical constants makes sense
on any inverse image. The representative by a located cone automatically
respects these characters. Thus the groupoid over the tropical base is
the core of the previously classified category of geometric points.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite

open ArithmeticSite (OrderedRankOne)
open SiteGeometry

/-- The endomorphism with constant value b on the scalar sheaf
evaluates to b, independently of the input. -/
def overTropical : ObjectProperty (Topos.Point scalars TropicalReal) :=
  fun p => ∀ (b : TropicalReal) (a : p.inv.obj scalars.obj),
    p.χ (p.inv.map (constantMap b) a) = b

abbrev Valued := overTropical.FullSubcategory

namespace Valued

theorem over_base (A : Model) : overTropical A.valued := by
  intro b a
  obtain ⟨U, x, s, rfl⟩ := A.point.toPresheafFiber_jointly_surjective (P := scalars.obj.obj) a
  exact A.evaluate_map (constantMap b) (U := U) x s

def ofModel (A : Model) : Valued := ⟨A.valued, over_base A⟩

/-- Transporting a character over the base along an arbitrary isomorphism
of inverse images yields the canonical evaluation on the model. -/
theorem compatible (A : Model) (p : Valued) (e : A.inverseImage ≅ p.obj.inv) :
    ∀ s, p.obj.χ (e.hom.app scalars.obj s) = A.character s := by
  let χ := p.obj.χ.comp (scalars.map e.hom)
  have hc : A.FixesConstants χ := by
    intro U x b
    let a := A.scalarGerm x (constant U b)
    have he : A.inverseImage.map (constantMap b) a = a :=
      A.point.toPresheafFiber_naturality_apply (constantMap b).hom U x (constant U b)
    change p.obj.χ (e.hom.app scalars.obj a) = b
    have h := e.hom.naturality_apply (constantMap b) a
    rw [he] at h
    rw [h]
    exact p.property b _
  exact fun s => DFunLike.congr_fun (A.character_unique χ hc) s

def realize : Core Model ⥤ Valued where
  obj X := ofModel X.of
  map {X Y} e := ObjectProperty.homMk (show X.of.valued.Arrow Y.of.valued from
    ⟨Model.fibers.mapIso e.iso, Model.character_map e.iso.hom⟩)
  map_id _ := overTropical.hom_ext (Subtype.ext (Iso.ext (Model.fibers.map_id _)))
  map_comp f g := overTropical.hom_ext
    (Subtype.ext (Iso.ext (Model.fibers.map_comp f.iso.hom g.iso.hom)))

instance : realize.Faithful where
  map_injective {X Y} f g h := by
    apply Core.hom_ext
    apply Model.fullyFaithful.homEquiv.injective
    exact congrArg (fun e : realize.obj X ⟶ realize.obj Y => e.hom.val.hom) h

instance : realize.Full where
  map_surjective {X Y} e := by
    obtain ⟨i, hi⟩ := Model.fullyFaithful.isoEquiv (X := X.of) (Y := Y.of) |>.surjective e.hom.val
    exact ⟨⟨i⟩, overTropical.hom_ext (Subtype.ext hi)⟩

instance : realize.EssSurj where
  mem_essImage p := by
    obtain ⟨A, ⟨e⟩⟩ := exists_model (asPoint p.obj.inv)
    let i : A.inverseImage ≅ p.obj.inv :=
      (inverseImages topology).mapIso e.symm.op ≪≫ comparison p.obj.inv
    let a : A.valued.Arrow p.obj := ⟨i, compatible A p i⟩
    exact ⟨⟨A⟩, ⟨overTropical.isoMk ((Groupoid.isoEquivHom A.valued p.obj).symm a)⟩⟩

instance : realize.IsEquivalence := {}

/-- All points over the tropical base and their isomorphisms. -/
def classification : Core (OrderedRankOne ⊕ Embedded) ≌ Valued :=
  strata.asEquivalence.core.trans realize.asEquivalence

end Valued
end ArithmeticTensor.ScalingSite
