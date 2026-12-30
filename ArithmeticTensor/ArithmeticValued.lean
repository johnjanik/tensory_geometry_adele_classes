module

public import ArithmeticTensor.ArithmeticGeometric
public import ArithmeticTensor.ArithmeticStalk

/-!
# Tropical-valued Arithmetic Site points (pages 4–5)

The ordered group and a character of its max-plus extension determine
a valued point. The character equation on an ordered isomorphism is
exactly the scalar equation on the whole inverse image.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ArithmeticSite

open MaxTropical Opposite
open scoped ArithmeticTensor

open Limits

/-- Naturality on generalized elements ensures that changing the
inverse image induces a homomorphism of the scalar stalks. -/
def scalarMap {P Q : Sets ⥤ Type} [PreservesFiniteLimits P] [PreservesFiniteLimits Q]
    (η : P ⟶ Q) : P.obj scalars.obj →+* Q.obj scalars.obj where
  toFun := η.app scalars.obj
  map_zero' := by
    have h := η.naturality_apply (0 : scalars.obj ⟶ scalars.obj) 0
    rwa [Topos.Scalars.eval_zero, Topos.Scalars.eval_zero] at h
  map_one' := by
    have h := η.naturality_apply (1 : scalars.obj ⟶ scalars.obj) 0
    rwa [Topos.Scalars.eval_one, Topos.Scalars.eval_one] at h
  map_add' a b := by
    obtain ⟨U, t, f, g, rfl, rfl⟩ := Topos.samples₂ P a b
    rw [← Topos.Scalars.eval_add, η.naturality_apply, Topos.Scalars.eval_add,
      η.naturality_apply, η.naturality_apply]
  map_mul' a b := by
    obtain ⟨U, t, f, g, rfl, rfl⟩ := Topos.samples₂ P a b
    rw [← Topos.Scalars.eval_mul, η.naturality_apply, Topos.Scalars.eval_mul,
      η.naturality_apply, η.naturality_apply]

structure Valued where
  H : RankGroup
  χ : MaxPlus H.carrier →+* TropicalReal

namespace Valued

variable (x y : Valued)

def point : Topos.Point scalars TropicalReal :=
  Topos.sitePoint scalars x.H.point (x.χ.comp x.H.stalkEquiv.toRingHom)

abbrev Arrow :=
  {u : x.H.carrier ≃+o y.H.carrier //
    ∀ a, y.χ ((RankGroup.ofOrderIso u).hom.onMax a) = x.χ a}

theorem compatible_iff (u : x.H.carrier ≃+o y.H.carrier) :
    (∀ a, y.χ ((RankGroup.ofOrderIso u).hom.onMax a) = x.χ a) ↔
    ∀ s, y.point.χ ((inverseImageIso x.H y.H u).hom.app scalars.obj s) = x.point.χ s := by
  change _ ↔ ∀ s, y.χ (y.H.stalkEquiv ((inverseImageIso x.H y.H u).hom.app scalars.obj s)) =
    x.χ (x.H.stalkEquiv s)
  simp only [RankGroup.inverseImageIso_scalars]
  constructor
  · exact fun h s => h _
  · intro h a
    obtain ⟨s, rfl⟩ := x.H.stalkEquiv.surjective a
    exact h s

def arrowEquiv : x.Arrow y ≃ x.point.Arrow y.point :=
  Equiv.subtypeEquiv (inverseImageIso x.H y.H) (compatible_iff x y)

/-- The page 5 description of tensor arrows on the entire semimodule category. -/
def reconstruction : x.point.TensorIso y.point ≃ x.Arrow y :=
  (Topos.tropicalReconstruction x.point y.point).trans (x.arrowEquiv y).symm

/-- All valued geometric points occur, even if given abstractly. -/
theorem exists_model (p : Topos.Point scalars TropicalReal) :
    ∃ x : Valued, Nonempty (x.point ≅ p) := by
  obtain ⟨H, ⟨e⟩⟩ := Geometric.exists_model p.inv
  let χ := (p.χ.comp (scalarMap e.hom)).comp H.stalkEquiv.symm.toRingHom
  let z : Valued := ⟨H, χ⟩
  have he (s : stalk H.point scalars.obj) :
      p.χ (e.hom.app scalars.obj s) = z.point.χ s := by
    change p.χ (e.hom.app scalars.obj s) =
      p.χ (e.hom.app scalars.obj (H.stalkEquiv.symm (H.stalkEquiv s)))
    rw [RingEquiv.symm_apply_apply]
  exact ⟨z, ⟨(Groupoid.isoEquivHom z.point p).symm (show z.point.Arrow p from ⟨e, he⟩)⟩⟩

variable {x y}
def identity (x : Valued) : x.Arrow x := by
  refine ⟨OrderAddMonoidIso.refl _, fun a => ?_⟩
  rcases maxCases a with rfl | ⟨k, rfl⟩
  · rw [map_zero]
  · rfl

def compose {z : Valued} (f : x.Arrow y) (g : y.Arrow z) : x.Arrow z := by
  refine ⟨f.val.trans g.val, fun a => ?_⟩
  rw [← f.property, ← g.property]
  rcases maxCases a with rfl | ⟨k, rfl⟩
  · simp only [map_zero]
  · rfl

def reverse (f : x.Arrow y) : y.Arrow x := by
  refine ⟨f.val.symm, fun a => ?_⟩
  rw [← f.property]
  apply congrArg
  rcases maxCases a with rfl | ⟨k, rfl⟩
  · simp only [map_zero]
  · change RankOne.finite (f.val (f.val.symm k)) = RankOne.finite k
    rw [f.val.apply_symm_apply]

instance : Groupoid Valued where
  Hom := Arrow
  id := identity
  comp := compose
  inv := reverse
  id_comp _ := Subtype.ext (OrderAddMonoidIso.ext (fun _ => rfl))
  comp_id _ := Subtype.ext (OrderAddMonoidIso.ext (fun _ => rfl))
  assoc _ _ _ := Subtype.ext (OrderAddMonoidIso.ext (fun _ => rfl))
  inv_comp f := Subtype.ext (OrderAddMonoidIso.ext f.val.apply_symm_apply)
  comp_inv f := Subtype.ext (OrderAddMonoidIso.ext f.val.symm_apply_apply)

def realize : Valued ⥤ Topos.Point scalars TropicalReal where
  obj := point
  map {x y} := x.arrowEquiv y
  map_id x := Subtype.ext (Iso.ext ((points ⋙ inverseImages).map_id x.H))
  map_comp f g := Subtype.ext (Iso.ext ((points ⋙ inverseImages).map_comp
    (RankGroup.ofOrderIso f.val).hom (RankGroup.ofOrderIso g.val).hom))

instance : realize.IsEquivalence where
  faithful := { map_injective := fun {x y} => (x.arrowEquiv y).injective }
  full := { map_surjective := fun {x y} => (x.arrowEquiv y).surjective }
  essSurj := { mem_essImage := exists_model }

/-- All tropical-valued points and their isomorphisms. -/
def classification : Valued ≌ Topos.Point scalars TropicalReal :=
  realize.asEquivalence

/-- Composition agrees with composition of the corresponding tensor arrows. -/
def fiberEquivalence : Valued ≌ Topos.Point.FiberPoint scalars TropicalReal :=
  classification.trans (Topos.Point.reconstructionEquivalence scalars TropicalReal add_self)

end Valued
end ArithmeticTensor.ArithmeticSite
