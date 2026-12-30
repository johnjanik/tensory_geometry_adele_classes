module

public import ArithmeticTensor.PointPairing
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Equivalence

/-! # The groupoid of valued points and the groupoid of their fiber functors -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v

namespace ArithmeticTensor.Topos

variable {C : Type v} [Category.{u} C] [HasFiniteLimits C] {O : Scalars C}
  {R : Type u} [CommSemiring R]

namespace Point

variable {p q s : Point O R}

/-- Arrows of valued points are isomorphisms of inverse images commuting
with the given characters. -/
instance : Groupoid (Point O R) where
  Hom := Arrow
  id := identity
  comp := compose
  inv := reverse
  id_comp f := Subtype.ext (Iso.ext (Category.id_comp f.val.hom))
  comp_id f := Subtype.ext (Iso.ext (Category.comp_id f.val.hom))
  assoc f g h := Subtype.ext (Iso.ext (Category.assoc f.val.hom g.val.hom h.val.hom))
  inv_comp f := Subtype.ext (Iso.ext f.val.inv_hom_id)
  comp_inv f := Subtype.ext (Iso.ext f.val.hom_inv_id)

theorem IsTensor.trans {η : p.omega ≅ q.omega} {θ : q.omega ≅ s.omega}
    (h : IsTensor η) (k : IsTensor θ) : IsTensor (η ≪≫ θ) := by
  constructor
  · change component θ.hom _ (component η.hom _ p.unitVec) = s.unitVec
    rw [show component η.hom _ p.unitVec = q.unitVec from h.unit]
    exact k.unit
  · intro M N H β v w
    change component θ.hom _ (component η.hom _ (β.eval p v w)) =
      β.eval s (component θ.hom _ (component η.hom M v))
        (component θ.hom _ (component η.hom N w))
    rw [h.pair, k.pair]

theorem IsTensor.symm {η : p.omega ≅ q.omega} (h : IsTensor η) : IsTensor η.symm := by
  refine ⟨h.unit.symm, ?_⟩
  intro M N H β v w
  apply (η.app H).toLinearEquivₛ.symm_apply_eq.mpr
  refine Eq.trans ?_ (h.pair β _ _).symm
  exact congrArg₂ (β.eval q · ·) ((η.app M).toLinearEquivₛ.apply_symm_apply v).symm
    ((η.app N).toLinearEquivₛ.apply_symm_apply w).symm

/-- The same family indexed by points, with tensor isomorphisms as arrows. -/
structure FiberPoint (O : Scalars C) (R : Type u) [CommSemiring R] where
  val : Point O R

instance : Groupoid (FiberPoint O R) where
  Hom x y := TensorIso x.val y.val
  id _ := ⟨Iso.refl _, ⟨rfl, fun _ _ _ => rfl⟩⟩
  comp f g := ⟨f.val ≪≫ g.val, f.property.trans g.property⟩
  inv f := ⟨f.val.symm, f.property.symm⟩
  id_comp f := Subtype.ext (Iso.ext (Category.id_comp f.val.hom))
  comp_id f := Subtype.ext (Iso.ext (Category.comp_id f.val.hom))
  assoc f g h := Subtype.ext (Iso.ext (Category.assoc f.val.hom g.val.hom h.val.hom))
  inv_comp f := Subtype.ext (Iso.ext f.val.inv_hom_id)
  comp_inv f := Subtype.ext (Iso.ext f.val.hom_inv_id)

def realize (O : Scalars C) (R : Type u) [CommSemiring R] :
    Point O R ⥤ FiberPoint O R where
  obj p := ⟨p⟩
  map {p q} α := (⟨shiftIso α, shift_isTensor α⟩ : TensorIso p q)
  map_id p := Subtype.ext (Iso.ext (shift_id p))
  map_comp α β := Subtype.ext (Iso.ext (shift_comp α β).symm)

instance (O : Scalars C) (R : Type u) [CommSemiring R] : (realize O R).EssSurj where
  mem_essImage x := ⟨x.val, ⟨Iso.refl x⟩⟩

instance (O : Scalars C) (R : Type u) [CommSemiring R] [Nontrivial R] :
    (realize O R).Faithful where
  map_injective {p q} f g he := by
    change (⟨shiftIso f, shift_isTensor f⟩ : TensorIso p q) = ⟨shiftIso g, shift_isTensor g⟩ at he
    exact shift_injective (congrArg (fun η : TensorIso p q => η.val.hom) he)

/-- Composition in the reconstruction is ordinary composition on both sides. -/
def reconstructionEquivalence (O : Scalars C) (R : Type u) [CommSemiring R] [Nontrivial R]
    [NoZeroDivisors R] (idem : ∀ a : R, a + a = a) :
    Point O R ≌ FiberPoint O R := by
  letI : (realize O R).Full := {
    map_surjective := fun {p q} η => ⟨reconstruction p q idem η,
      (reconstruction p q idem).symm_apply_apply η⟩ }
  letI : (realize O R).IsEquivalence := {}
  exact (realize O R).asEquivalence

end Point
end ArithmeticTensor.Topos
