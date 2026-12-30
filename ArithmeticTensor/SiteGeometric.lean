module

public import ArithmeticTensor.SiteFibers
public import ArithmeticTensor.PointOps
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Types.Equalizers

/-!
# Geometric points of a small site

A geometric inverse image on sheaves extends along sheafification to a
left exact left adjoint on presheaves. On representables it gives a flat
functor, and inverting covering sieves makes the functor continuous.
We compare the resulting stalk with the original functor on all sheaves.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.SiteGeometry

open Opposite Limits

variable {C : Type} [SmallCategory C] {J : GrothendieckTopology C}
  {X Y : C} {S T : Cᵒᵖ ⥤ Type}

section Presheaves

variable (F : (Cᵒᵖ ⥤ Type) ⥤ Type) [F.IsLeftAdjoint]

/-- Every section of the image comes from a representable. A missing
element would give two different maps to Bool agreeing on all generators. -/
theorem represented (s : F.obj S) :
    ∃ (X : C) (x : F.obj (yoneda.obj X)) (a : yoneda.obj X ⟶ S), F.map a x = s := by
  classical
  by_contra hs
  let f : F.obj S ⟶ Bool := ↾fun t => decide (t = s)
  let g : F.obj S ⟶ Bool := ↾fun _ => false
  let adj := Adjunction.ofIsLeftAdjoint F
  have he : f = g := by
    apply (adj.homEquiv S Bool).injective
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro a
    let k : yoneda.obj U.unop ⟶ S := yonedaEquiv.symm a
    have h : F.map k ≫ f = F.map k ≫ g := by
      apply ConcreteCategory.hom_ext
      intro x
      exact decide_eq_false (fun e => hs ⟨U.unop, x, k, e⟩)
    have e := congrArg (adj.homEquiv _ Bool) h
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_left] at e
    have he := congrArg yonedaEquiv e
    rw [yonedaEquiv_comp, yonedaEquiv_comp, show yonedaEquiv k = a from
      yonedaEquiv.apply_symm_apply a] at he
    exact he
  have h : decide (s = s) = false := ConcreteCategory.congr_hom he s
  simp at h

variable [PreservesFiniteLimits F]

theorem refine_equal (f g : yoneda.obj X ⟶ S) (x : F.obj (yoneda.obj X))
    (h : F.map f x = F.map g x) :
    ∃ (Y : C) (y : F.obj (yoneda.obj Y)) (k : Y ⟶ X),
      F.map (yoneda.map k) y = x ∧ yoneda.map k ≫ f = yoneda.map k ≫ g := by
  let e := PreservesEqualizer.iso F f g ≪≫ Types.equalizerIso _ _
  let t := e.inv ⟨x, h⟩
  have he : e.inv ≫ F.map (equalizer.ι f g) = ↾Subtype.val := by
    simp only [e, Iso.trans_inv, Category.assoc, PreservesEqualizer.iso_inv_ι,
      Types.equalizerIso_inv_comp_ι]
  have ht : F.map (equalizer.ι f g) t = x := ConcreteCategory.congr_hom he ⟨x, h⟩
  obtain ⟨Y, y, a, ha⟩ := represented F t
  refine ⟨Y, y, yoneda.preimage (a ≫ equalizer.ι f g), ?_, ?_⟩
  · rw [yoneda.map_preimage, F.map_comp_apply, ha, ht]
  · rw [yoneda.map_preimage, Category.assoc, Category.assoc, equalizer.condition]

theorem flat : IsCofiltered (yoneda ⋙ F).Elements where
  nonempty := by
    let t := (PreservesTerminal.iso F ≪≫ Types.terminalIso).inv ⟨⟩
    obtain ⟨X, x, -, -⟩ := represented F t
    exact ⟨(yoneda ⋙ F).elementsMk X x⟩
  cone_objs := by
    rintro @⟨X, x⟩ @⟨Y, y⟩
    change F.obj (yoneda.obj X) at x
    change F.obj (yoneda.obj Y) at y
    obtain ⟨U, t, f, g, rfl, rfl⟩ := Topos.samples₂ F x y
    obtain ⟨Z, z, a, rfl⟩ := represented F t
    refine ⟨(yoneda ⋙ F).elementsMk Z z,
      Functor.Elements.homMk (yoneda.preimage (a ≫ f)) ?_,
      Functor.Elements.homMk (yoneda.preimage (a ≫ g)) ?_, trivial⟩
    · exact (congrArg (fun k => F.map k z) (yoneda.map_preimage _)).trans (F.map_comp_apply _ _ _)
    · exact (congrArg (fun k => F.map k z) (yoneda.map_preimage _)).trans (F.map_comp_apply _ _ _)
  cone_maps := by
    rintro @⟨X, x⟩ @⟨Y, y⟩ f g
    obtain ⟨Z, z, a, ha, h⟩ := refine_equal F (yoneda.map f.hom) (yoneda.map g.hom) x
      (f.map_val.trans g.map_val.symm)
    rw [← yoneda.map_comp, ← yoneda.map_comp] at h
    exact ⟨(yoneda ⋙ F).elementsMk Z z, Functor.Elements.homMk a ha,
      Functor.Elements.hom_ext (yoneda.map_injective h)⟩

end Presheaves

variable (P : Sheaf J Type ⥤ Type) [P.IsLeftAdjoint] [PreservesFiniteLimits P]

abbrev extend := presheafToSheaf J Type ⋙ P

theorem cover_iso (R : Sieve X) (hR : R ∈ J X) :
    IsIso ((presheafToSheaf J Type).map R.functorInclusion) := by
  apply (J.W_iff _).mp
  intro Q hQ
  rw [Function.bijective_iff_existsUnique]
  exact Presieve.isSheafFor_iff_yonedaSheafCondition.mp
    ((isSheaf_iff_isSheaf_of_type J Q).mp hQ R hR)

/-- Restriction to sheafified representables, with the covering
condition proved using the sieve as a subpresheaf. -/
def asPoint : J.Point.{0} where
  fiber := yoneda ⋙ extend P
  isCofiltered := flat (extend P)
  initiallySmall := initiallySmall_of_essentiallySmall _
  jointly_surjective {X} R hR x := by
    let _ := cover_iso R hR
    have hi : IsIso ((extend P).map R.functorInclusion) :=
      inferInstanceAs (IsIso (P.map ((presheafToSheaf J Type).map R.functorInclusion)))
    obtain ⟨t, ht⟩ := ((isIso_iff_bijective _).mp hi).surjective x
    obtain ⟨Y, y, a, rfl⟩ := represented (extend P) t
    let f : Y ⟶ X := (yonedaEquiv a).val
    have he : yoneda.map f = a ≫ R.functorInclusion := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp]
      rfl
    refine ⟨Y, f, (yonedaEquiv a).property, y, ?_⟩
    exact (congrArg (fun k => (extend P).map k y) he).trans
      (((extend P).map_comp_apply _ _ _).trans ht)

def compare (S : Cᵒᵖ ⥤ Type) : (asPoint P).presheafFiber.obj S ⟶ (extend P).obj S :=
  (asPoint P).presheafFiberDesc (P := S)
    (fun X x => ↾fun a => (extend P).map (yonedaEquiv.symm a) x) (by
      intro U V k x
      apply ConcreteCategory.hom_ext
      intro a
      exact (congrArg (fun f => (extend P).map f x)
        (yonedaEquiv_symm_naturality_left k S a).symm).trans
        ((extend P).map_comp_apply _ _ _))

theorem compare_germ (x : (asPoint P).fiber.obj X) (a : S.obj (op X)) :
    compare P S (germ (asPoint P) S x a) = (extend P).map (yonedaEquiv.symm a) x :=
  ConcreteCategory.congr_hom ((asPoint P).toPresheafFiber_presheafFiberDesc
    (P := S) (fun _ y => ↾fun b => (extend P).map (yonedaEquiv.symm b) y) _ X x) a

theorem compare_bijective (S : Cᵒᵖ ⥤ Type) : Function.Bijective (compare P S) := by
  constructor
  · intro s t h
    obtain ⟨X, x, a, b, rfl, rfl⟩ :=
      (asPoint P).toPresheafFiber_jointly_surjective₂ (P := S) s t
    rw [compare_germ, compare_germ] at h
    obtain ⟨Y, y, k, hy, hk⟩ := refine_equal (extend P)
      (yonedaEquiv.symm a) (yonedaEquiv.symm b) x h
    rw [yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left] at hk
    have he : S.map k.op a = S.map k.op b := yonedaEquiv.symm.injective hk
    have hx : (asPoint P).fiber.map k y = x := hy
    rw [← hx]
    exact ((asPoint P).toPresheafFiber_w_apply k y S a).symm.trans
      ((congrArg (germ (asPoint P) S (X := Y) y) he).trans
        ((asPoint P).toPresheafFiber_w_apply k y S b))
  · intro s
    obtain ⟨X, x, a, ha⟩ := represented (extend P) s
    refine ⟨germ (asPoint P) S (X := X) x (yonedaEquiv a), ?_⟩
    exact (compare_germ P (X := X) x (yonedaEquiv a)).trans
      ((congrArg (fun k => (extend P).map k x) (yonedaEquiv.symm_apply_apply a)).trans ha)

def presheafComparison : (asPoint P).presheafFiber (A := Type) ≅ extend P :=
  NatIso.ofComponents (fun S => (Equiv.ofBijective (compare P S) (compare_bijective P S)).toIso)
    (by
      intro U V f
      apply ConcreteCategory.hom_ext
      intro s
      obtain ⟨X, x, a, rfl⟩ := (asPoint P).toPresheafFiber_jointly_surjective (P := U) s
      change compare P V ((asPoint P).presheafFiber.map f (germ (asPoint P) U x a)) =
        (extend P).map f (compare P U (germ (asPoint P) U x a))
      rw [GrothendieckTopology.Point.toPresheafFiber_naturality_apply, compare_germ, compare_germ]
      exact (congrArg (fun k => (extend P).map k x)
        (yonedaEquiv_symm_naturality_right X f a).symm).trans
        ((extend P).map_comp_apply _ _ _))

def comparison : (asPoint P).sheafFiber (A := Type) ≅ P :=
  Functor.isoWhiskerLeft (sheafToPresheaf J Type) (presheafComparison P) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso (sheafificationAdjunction J Type).counit) P ≪≫
    P.leftUnitor

variable (J)

/-- Inverse images of geometric morphisms from sets, with all natural transformations. -/
def isInverseImage : ObjectProperty (Sheaf J Type ⥤ Type) :=
  fun F => F.IsLeftAdjoint ∧ PreservesFiniteLimits F

abbrev InverseImage := (isInverseImage J).FullSubcategory

def realize : J.Point.{0}ᵒᵖ ⥤ InverseImage J :=
  (isInverseImage J).lift (inverseImages J) (fun p => by
    change (p.unop.sheafFiber (A := Type)).IsLeftAdjoint ∧
      PreservesFiniteLimits (p.unop.sheafFiber (A := Type))
    exact ⟨inferInstance, inferInstance⟩)

def fullyFaithful : (realize J).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := (isInverseImage J).ι) (inverseImagesFullyFaithful J)

instance : (realize J).IsEquivalence where
  faithful := (fullyFaithful J).faithful
  full := (fullyFaithful J).full
  essSurj := {
    mem_essImage := fun F => by
      let _ : F.obj.IsLeftAdjoint := F.property.1
      let _ : PreservesFiniteLimits F.obj := F.property.2
      exact ⟨op (asPoint F.obj), ⟨(isInverseImage J).isoMk (comparison F.obj)⟩⟩ }

/-- Flat continuous point functors versus geometric inverse images. -/
def equivalence : J.Point.{0}ᵒᵖ ≌ InverseImage J := (realize J).asEquivalence

end ArithmeticTensor.SiteGeometry
