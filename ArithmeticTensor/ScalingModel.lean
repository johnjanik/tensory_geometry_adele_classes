module

public import ArithmeticTensor.ScalingSupport
public import ArithmeticTensor.ArithmeticPoints

/-!
# Located positive cones

An additive monotone map to the reals specifies the location of each
positive element. Restrict the cone to the elements located in a given
open. The resulting functor is flat and continuous for the open-cover
topology. Morphisms are precisely the embeddings preserving location.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ScalingSite

open ArithmeticSite (RankGroup base)
open Opposite GrothendieckTopology.Point

structure Model where
  H : RankGroup
  value : H.carrier →+ ℝ
  mono : Monotone value

namespace Model

variable (A : Model)

def place (x : A.H.Positive) : Ray :=
  ⟨A.value x.elem, by rw [← map_zero A.value]; exact A.mono x.elem_pos.le⟩

theorem place_times (n : ℕ+) (x : A.H.Positive) :
    A.place (x.times n) = dil n (A.place x) := by
  apply NNReal.coe_injective
  change A.value (x.times n).elem = ((dil n (A.place x)) : ℝ)
  rw [RankGroup.Positive.elem_times, map_nsmul, nsmul_eq_mul]
  rw [dil, NNReal.coe_mul, NNReal.coe_natCast]
  rfl

def fiber : Domain ⥤ Type where
  obj U := {x : A.H.Positive // A.place x ∈ U.opens}
  map {U V} f := ↾(fun x => ⟨x.val.times f.n, by rw [place_times]; exact f.maps _ x.property⟩)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ArithmeticSite.act_one A.H.cone x.val
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ArithmeticSite.act_mul A.H.cone g.n f.n x.val

def global (x : A.H.Positive) : A.fiber.obj whole := ⟨x, trivial⟩

theorem flat : IsCofiltered A.fiber.Elements where
  nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty A.H.Positive)
    exact ⟨A.fiber.elementsMk whole (A.global x)⟩
  cone_objs := by
    rintro @⟨U, x⟩ @⟨V, y⟩
    obtain ⟨z, m, n, hm, hn⟩ := RankGroup.Positive.common x.val y.val
    let W := meet (pre m U) (pre n V)
    let f : W ⟶ U := ⟨m, fun _ h => h.1⟩
    let g : W ⟶ V := ⟨n, fun _ h => h.2⟩
    have hz : A.place z ∈ W.opens := by
      change dil m (A.place z) ∈ U.opens ∧ dil n (A.place z) ∈ V.opens
      rw [← place_times, ← place_times, hm, hn]
      exact ⟨x.property, y.property⟩
    exact ⟨A.fiber.elementsMk W ⟨z, hz⟩, Functor.Elements.homMk f (Subtype.ext hm),
      Functor.Elements.homMk g (Subtype.ext hn), trivial⟩
  cone_maps := by
    rintro @⟨U, x⟩ @⟨V, y⟩ f g
    have he : f = g := Functor.Elements.hom_ext (Hom.ext
      (A.H.cone_flat.free x.val (m := f.hom.n) (n := g.hom.n)
        (congrArg Subtype.val (f.map_val.trans g.map_val.symm))))
    exact ⟨_, 𝟙 _, by rw [he]⟩

def point : SitePoint where
  fiber := A.fiber
  isCofiltered := A.flat
  initiallySmall := initiallySmall_of_essentiallySmall _
  jointly_surjective {U} S hs x := by
    obtain ⟨V, f, hf, h1, hv⟩ := hs _ x.property
    refine ⟨V, f, hf, ⟨x.val, hv⟩, Subtype.ext ?_⟩
    change x.val.times f.n = x.val
    rw [h1]
    exact ArithmeticSite.act_one A.H.cone x.val

theorem map_up (U : Domain) (x : A.fiber.obj U) :
    A.fiber.map (up U) x = A.global x.val :=
  Subtype.ext (ArithmeticSite.act_one A.H.cone x.val)

theorem location_global (x : A.H.Positive) :
    location A.point (A.global x) = A.place x := by
  symm
  apply location_ext
  intro U hx
  exact (lives_iff A.point _ U).mp ⟨⟨x, hx⟩, A.map_up U _⟩

@[ext] structure Hom (A B : Model) where
  hom : A.H ⟶ B.H
  comm : ∀ x, B.value (hom.hom x) = A.value x

instance : Category Model where
  Hom := Hom
  id _ := ⟨𝟙 _, fun _ => rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun x => (g.comm _).trans (f.comm x)⟩

variable {A B : Model}

theorem Hom.place_eq (f : A ⟶ B) (x : A.H.Positive) :
    B.place (f.hom.onCone x) = A.place x := NNReal.coe_injective (f.comm x.elem)

def transform (f : A ⟶ B) : A.fiber ⟶ B.fiber where
  app U := ↾(fun x => ⟨f.hom.onCone x.val, by rw [f.place_eq]; exact x.property⟩)
  naturality U V k := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (f.hom.onCone_times k.n x.val)

/-- Restrict a transformation to the whole space and forget the
automatically satisfied membership in the whole space. -/
def restrict (η : A.fiber ⟶ B.fiber) : A.H.cone ⟶ B.H.cone where
  app _ := ↾(fun x => (η.app whole (A.global x)).val)
  naturality _ _ n := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg Subtype.val (η.naturality_apply (scale n) (A.global x))

theorem restrict_injective :
    Function.Injective (restrict (A := A) (B := B)) := by
  intro η θ h
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  apply push_injective B.point U
  change B.fiber.map (up U) (η.app U x) = B.fiber.map (up U) (θ.app U x)
  rw [← η.naturality_apply, ← θ.naturality_apply, map_up]
  exact Subtype.ext (congrArg (fun k : A.H.cone ⟶ B.H.cone => k.app base x.val) h)

theorem transform_surjective :
    Function.Surjective (transform (A := A) (B := B)) := by
  intro η
  obtain ⟨f, hf⟩ := RankGroup.coneMap_surjective (restrict η)
  obtain ⟨x⟩ := (inferInstance : Nonempty A.H.Positive)
  have he : B.place (f.onCone x) = A.place x := by
    have hx : f.onCone x = (η.app whole (A.global x)).val :=
      congrArg (fun k : A.H.cone ⟶ B.H.cone => k.app base x) hf
    rw [hx, ← location_global, ← location_global]
    exact (location_natural A.point (A.global x) (q := B.point) η).symm
  have hc : B.value.comp f.hom = A.value :=
    RankOne.hom_ext x.elem_pos.ne' (congrArg (fun t : Ray => (t : ℝ)) he)
  exact ⟨⟨f, fun y => DFunLike.congr_fun hc y⟩, restrict_injective hf⟩

def points : Model ⥤ SitePointᵒᵖ where
  obj A := op A.point
  map {A B} f := (show B.point ⟶ A.point from ⟨transform f⟩).op
  map_id _ := Quiver.Hom.unop_inj (hom_ext rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (hom_ext rfl)

instance : points.Faithful where
  map_injective {A B} f g h := by
    have e : transform f = transform g :=
      congrArg (fun t : op A.point ⟶ op B.point => t.unop.hom) h
    exact Hom.ext (RankGroup.coneMap_injective (congrArg restrict e))

instance : points.Full where
  map_surjective {A B} η := by
    obtain ⟨f, hf⟩ := transform_surjective (A := A) (B := B) η.unop.hom
    exact ⟨f, Quiver.Hom.unop_inj (hom_ext hf)⟩

end Model
end ArithmeticTensor.ScalingSite
