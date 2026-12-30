module

public import ArithmeticTensor.ArithmeticAdele
public import ArithmeticTensor.ScalingValued

/-!
# The two sets of tropical points on page 1

The finite part of an Arithmetic Site character gives the location map
of a Scaling Site model. Character compatibility is exactly preservation
of this map. We compare point groupoids and then their isomorphism classes.
No equivalence of categories of representations is used.
-/

@[expose] public section

open CategoryTheory NumberField
open scoped ArithmeticTensor NumberField.AdeleRing
noncomputable section

namespace ArithmeticTensor
namespace ArithmeticSite.Valued

open ScalingSite (Model)

/-- The location of x in the cone is the value of its finite tropical scalar. -/
def located (x : Valued) : Model :=
  ⟨x.H, RankOne.restriction x.χ, RankOne.restriction_mono x.χ⟩

def locatedIso {x y : Valued} (f : x.Arrow y) : x.located ≅ y.located where
  hom := ⟨(RankGroup.ofOrderIso f.val).hom, (compatible_restriction x y f.val).mp f.property⟩
  inv := ⟨(RankGroup.ofOrderIso f.val).inv,
    (compatible_restriction y x f.val.symm).mp (reverse f).property⟩
  hom_inv_id := Model.Hom.ext (RankGroup.ofOrderIso f.val).hom_inv_id
  inv_hom_id := Model.Hom.ext (RankGroup.ofOrderIso f.val).inv_hom_id

def locate : Valued ⥤ Core Model where
  obj x := ⟨x.located⟩
  map f := ⟨locatedIso f⟩
  map_id _ := Core.hom_ext <| Model.Hom.ext <| RankGroup.Hom.ext <|
    AddMonoidHom.ext fun _ => rfl
  map_comp _ _ := Core.hom_ext <| Model.Hom.ext <| RankGroup.Hom.ext <|
    AddMonoidHom.ext fun _ => rfl

instance : locate.Faithful where
  map_injective {x y} _ _ h :=
    Subtype.ext (OrderAddMonoidIso.ext fun q =>
      congrArg (fun k : locate.obj x ⟶ locate.obj y => k.iso.hom.hom.hom q) h)

instance : locate.Full where
  map_surjective {x y} f := by
    let e : x.H ≅ y.H :=
      { hom := f.iso.hom.hom
        inv := f.iso.inv.hom
        hom_inv_id := congrArg (fun h : x.located ⟶ x.located => h.hom) f.iso.hom_inv_id
        inv_hom_id := congrArg (fun h : y.located ⟶ y.located => h.hom) f.iso.inv_hom_id }
    let g : x.Arrow y := ⟨RankGroup.toOrderIso e,
      (compatible_restriction x y _).mpr f.iso.hom.comm⟩
    exact ⟨g, Core.hom_ext (Model.Hom.ext (RankGroup.Hom.ext
      (AddMonoidHom.ext fun _ => rfl)))⟩

theorem located_surjective : Function.Surjective located := by
  rintro ⟨H, f, hf⟩
  refine ⟨⟨H, RankOne.character f hf⟩, ?_⟩
  simp only [located, RankOne.restriction_character]

instance : locate.EssSurj where
  mem_essImage y := by
    obtain ⟨x, hx⟩ := located_surjective y.of
    exact ⟨x, ⟨eqToIso (congrArg Core.mk hx)⟩⟩

instance : locate.IsEquivalence := {}

/-- Located cones give precisely the Scaling Site points fixing tropical constants. -/
def toScaling : Valued ≌ ScalingSite.Valued :=
  locate.asEquivalence.trans ScalingSite.Valued.realize.asEquivalence

end ArithmeticSite.Valued

namespace RationalAdele

/-- For the representative a this uses q ↦ |a∞| q as location. -/
def scalingPoint (a : 𝔸[ℚ]) : ScalingSite.Valued :=
  ScalingSite.Valued.ofModel (valued a).located

theorem scaling_location (a : 𝔸[ℚ]) (q : (valued a).H.carrier) :
    (valued a).located.value q = |arch a| * ((q : ℚ) : ℝ) :=
  valued_restriction a q

/-- The Scaling Site side of the page 1 bijection. -/
def scalingEquiv : DoubleQuotient ≃ Skeleton ScalingSite.Valued :=
  valuedEquiv.trans ArithmeticSite.Valued.toScaling.skeletonIsoCat.objEquiv

theorem scalingEquiv_apply (a : 𝔸[ℚ]) :
    scalingEquiv (doubleClass a) = toSkeleton (scalingPoint a) :=
  congr_toSkeleton_of_iso (ArithmeticSite.Valued.toScaling.functor.mapIso
    (fromSkeletonToSkeletonIso (valued a)))

theorem scaling_iso_iff (a b : 𝔸[ℚ]) :
    Nonempty (scalingPoint a ≅ scalingPoint b) ↔ doubleClass a = doubleClass b := by
  rw [← toSkeleton_eq_toSkeleton_iff, ← scalingEquiv_apply, ← scalingEquiv_apply,
    scalingEquiv.injective.eq_iff]

theorem scaling_tensorIso_iff (a b : 𝔸[ℚ]) :
    Nonempty ((scalingPoint a).obj.TensorIso (scalingPoint b).obj) ↔
      doubleClass a = doubleClass b := by
  rw [← scaling_iso_iff, (Topos.tropicalReconstruction _ _).nonempty_congr]
  constructor
  · rintro ⟨e⟩
    exact ⟨ScalingSite.overTropical.isoMk ((Groupoid.isoEquivHom _ _).symm e)⟩
  · rintro ⟨e⟩
    exact ⟨e.hom.hom⟩

/-- Both parameterizations use the very same double class. -/
def pointClasses : Skeleton ArithmeticPoint ≃ Skeleton ScalingSite.Valued :=
  arithmeticEquiv.symm.trans scalingEquiv

theorem pointClasses_apply (a : 𝔸[ℚ]) :
    pointClasses (toSkeleton (arithmeticPoint a)) = toSkeleton (scalingPoint a) := by
  rw [← arithmeticEquiv_apply, pointClasses, Equiv.trans_apply, Equiv.symm_apply_apply,
    scalingEquiv_apply]

end RationalAdele
end ArithmeticTensor
