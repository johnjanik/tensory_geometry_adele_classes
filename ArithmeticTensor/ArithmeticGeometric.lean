module

public import ArithmeticTensor.ArithmeticInverseImage
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Types.Equalizers

/-!
# From geometric inverse images to flat actions

A left exact left adjoint to sets need not come with a site presentation.
Restrict to representables. The adjunction supplies representatives of
elements, and preservation of products and equalizers gives flatness.
The resulting site point has the original inverse image on all sheaves.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ArithmeticSite

open Opposite Limits
namespace Geometric

variable {S T : Sets} {X Y : Base}

abbrev generators : Base ⥤ Sets where
  obj := represent
  map f := ObjectProperty.homMk (yoneda.map f)
  map_id X := Sheaf.hom_ext (yoneda.map_id X)
  map_comp f g := Sheaf.hom_ext (yoneda.map_comp f g)

theorem generators_full (f : represent X ⟶ represent Y) :
    ∃ k : X ⟶ Y, generators.map k = f := by
  refine ⟨f.hom.app (op X) (𝟙 X), Sheaf.hom_ext ?_⟩
  apply yonedaEquiv.injective
  exact Category.id_comp (show X ⟶ Y from f.hom.app (op X) (𝟙 X))

theorem generators_faithful {k l : X ⟶ Y} (e : generators.map k = generators.map l) :
    k = l := by
  have he : 𝟙 X ≫ k = 𝟙 X ≫ l :=
    congrArg (fun f : represent X ⟶ represent Y => f.hom.app (op X) (𝟙 X)) e
  rwa [Category.id_comp, Category.id_comp] at he

theorem section_ext {f g : represent X ⟶ S}
    (e : f.hom.app (op X) (𝟙 X) = g.hom.app (op X) (𝟙 X)) : f = g :=
  Sheaf.hom_ext (yonedaEquiv.injective e)

theorem section_pre (k : X ⟶ Y) (a : S.obj.obj (op Y)) :
    generators.map k ≫ sectionMap (P := S) a = sectionMap (P := S) (S.obj.map k.op a) := by
  apply section_ext
  change S.obj.map (𝟙 X ≫ k).op a = _
  rw [Category.id_comp, sectionMap_id]

theorem section_post (f : S ⟶ T) (a : S.obj.obj (op X)) :
    sectionMap (P := S) a ≫ f = sectionMap (P := T) (f.hom.app (op X) a) := by
  apply section_ext
  change f.hom.app (op X) ((sectionMap (P := S) a).hom.app (op X) (𝟙 X)) = _
  rw [sectionMap_id, sectionMap_id]

theorem sections_detect {f g : S ⟶ T}
    (h : ∀ (a : S.obj.obj (op base)),
      sectionMap (P := S) a ≫ f = sectionMap (P := S) a ≫ g) : f = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext X
  obtain rfl : X = op base := Subsingleton.elim _ _
  apply ConcreteCategory.hom_ext
  intro a
  have he := congrArg (fun t : represent base ⟶ T => t.hom.app (op base) (𝟙 base)) (h a)
  have ha := sectionMap_id (P := S) a
  exact (congrArg (f.hom.app (op base)) ha).symm.trans
    (he.trans (congrArg (g.hom.app (op base)) ha))

variable (P : Sets ⥤ Type) [P.IsLeftAdjoint]

/-- A left adjoint sends the family of all sections to a jointly
surjective family. Compare the transposes of two functions to Bool. -/
theorem represented (s : P.obj S) :
    ∃ (x : P.obj (represent base)) (a : S.obj.obj (op base)),
      P.map (sectionMap (P := S) a) x = s := by
  classical
  by_contra hs
  let f : P.obj S ⟶ Bool := ↾fun t => decide (t = s)
  let g : P.obj S ⟶ Bool := ↾fun _ => false
  let adj := Adjunction.ofIsLeftAdjoint P
  have he : f = g := by
    apply (adj.homEquiv S Bool).injective
    apply sections_detect
    intro a
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
    apply congrArg
    apply ConcreteCategory.hom_ext
    intro x
    exact decide_eq_false (fun h => hs ⟨x, a, h⟩)
  have h : decide (s = s) = false := ConcreteCategory.congr_hom he s
  simp at h

variable [PreservesFiniteLimits P]

/-- Equal images of two arrows admit a common refinement on the site. -/
theorem refine_equal (f g : represent base ⟶ S) (x : P.obj (represent base))
    (h : P.map f x = P.map g x) :
    ∃ (y : P.obj (represent base)) (k : base ⟶ base),
      P.map (generators.map k) y = x ∧ generators.map k ≫ f = generators.map k ≫ g := by
  let e := PreservesEqualizer.iso P f g ≪≫ Types.equalizerIso _ _
  let t := e.inv ⟨x, h⟩
  have he : e.inv ≫ P.map (equalizer.ι f g) = ↾Subtype.val := by
    simp only [e, Iso.trans_inv, Category.assoc, PreservesEqualizer.iso_inv_ι,
      Types.equalizerIso_inv_comp_ι]
  have ht : P.map (equalizer.ι f g) t = x := ConcreteCategory.congr_hom he ⟨x, h⟩
  obtain ⟨y, a, ha⟩ := represented P t
  obtain ⟨k, hk⟩ := generators_full (sectionMap (P := equalizer f g) a ≫ equalizer.ι f g)
  refine ⟨y, k, ?_, ?_⟩
  · rw [hk, P.map_comp_apply, ha, ht]
  · rw [hk, Category.assoc, Category.assoc, equalizer.condition]

theorem flat : Flat (generators ⋙ P) where
  inhabited := by
    let t := (PreservesTerminal.iso P ≪≫ Types.terminalIso).inv ⟨⟩
    obtain ⟨x, -, -⟩ := represented P t
    exact ⟨x⟩
  common x y := by
    change P.obj (represent base) at x y
    obtain ⟨U, t, f, g, rfl, rfl⟩ := Topos.samples₂ P x y
    obtain ⟨z, a, rfl⟩ := represented P t
    obtain ⟨m, hm⟩ := generators_full (sectionMap (P := U) a ≫ f)
    obtain ⟨n, hn⟩ := generators_full (sectionMap (P := U) a ≫ g)
    refine ⟨z, m, n, ?_, ?_⟩
    · exact (congrArg (fun k => P.map k z) hm).trans (P.map_comp_apply _ _ _)
    · exact (congrArg (fun k => P.map k z) hn).trans (P.map_comp_apply _ _ _)
  free x m n h := by
    obtain ⟨_, k, _, hk⟩ := refine_equal P (generators.map (show base ⟶ base from m))
      (generators.map (show base ⟶ base from n)) x h
    rw [← generators.map_comp, ← generators.map_comp] at hk
    exact mul_right_cancel (show m * (show ℕ+ from k) = n * (show ℕ+ from k) from
      generators_faithful hk)

def asPoint : SitePoint := ofFlat (generators ⋙ P) (flat P)

/-- Descent from the presentation of a stalk to the given inverse image. -/
def compare (S : Sets) : stalk (asPoint P) S ⟶ P.obj S :=
  (asPoint P).presheafFiberDesc (P := S.obj)
    (fun X x => ↾fun a => P.map (sectionMap (P := S) (X := X) a) x) (by
      intro U V k x
      apply ConcreteCategory.hom_ext
      intro a
      exact (congrArg (fun f => P.map f x) (section_pre (S := S) k a).symm).trans
        (P.map_comp_apply _ _ _))

theorem compare_germ (x : (asPoint P).fiber.obj X) (a : S.obj.obj (op X)) :
    compare P S (germ (asPoint P) S x a) = P.map (sectionMap (P := S) a) x :=
  ConcreteCategory.congr_hom ((asPoint P).toPresheafFiber_presheafFiberDesc
    (P := S.obj) (fun U y => ↾fun b => P.map (sectionMap (P := S) (X := U) b) y) _ X x) a

theorem compare_bijective (S : Sets) : Function.Bijective (compare P S) := by
  constructor
  · intro s t h
    obtain ⟨X, x, a, b, rfl, rfl⟩ := germ_cases₂ (p := asPoint P) (P := S) s t
    obtain rfl : X = base := Subsingleton.elim _ _
    rw [compare_germ, compare_germ] at h
    obtain ⟨y, k, hy, hk⟩ := refine_equal P (sectionMap (P := S) a) (sectionMap (P := S) b) x h
    rw [section_pre, section_pre] at hk
    have he : S.obj.map k.op a = S.obj.map k.op b :=
      (sectionMap_id (P := S) (S.obj.map k.op a)).symm.trans
        ((congrArg (fun f : represent base ⟶ S => f.hom.app (op base) (𝟙 base)) hk).trans
          (sectionMap_id (P := S) (S.obj.map k.op b)))
    have hx : (asPoint P).fiber.map k y = x := hy
    rw [← hx]
    exact (germ_res (asPoint P) S k y a).symm.trans
      ((congrArg (germ (asPoint P) S (X := base) y) he).trans (germ_res (asPoint P) S k y b))
  · intro s
    obtain ⟨x, a, ha⟩ := represented P s
    exact ⟨germ (asPoint P) S (X := base) x a, (compare_germ P (S := S) x a).trans ha⟩

def comparison : (asPoint P).sheafFiber (A := Type) ≅ P :=
  NatIso.ofComponents (fun S => (Equiv.ofBijective (compare P S) (compare_bijective P S)).toIso)
    (by
      intro U V f
      apply ConcreteCategory.hom_ext
      intro s
      obtain ⟨X, x, a, rfl⟩ := germ_cases (p := asPoint P) (P := U) s
      change compare P V ((asPoint P).sheafFiber.map f (germ (asPoint P) U x a)) =
        P.map f (compare P U (germ (asPoint P) U x a))
      rw [germ_map, compare_germ, compare_germ]
      exact (congrArg (fun k => P.map k x) (section_post f a).symm).trans
        (P.map_comp_apply _ _ _))

/-- Every geometric inverse image comes from an ordered rank-one group,
even when no site point was supplied as part of the data. -/
theorem exists_model :
    ∃ H : RankGroup, Nonempty (H.point.sheafFiber (A := Type) ≅ P) := by
  obtain ⟨H, ⟨e⟩⟩ := exists_rankGroup (asPoint P)
  exact ⟨H, ⟨inverseImages.mapIso e.symm.op ≪≫ comparison P⟩⟩

/-- The entire category of inverse images, with natural transformations. -/
def isInverseImage : ObjectProperty (Sets ⥤ Type) :=
  fun F => F.IsLeftAdjoint ∧ PreservesFiniteLimits F

abbrev InverseImage := isInverseImage.FullSubcategory

def realize : RankGroup ⥤ InverseImage :=
  isInverseImage.lift (points ⋙ inverseImages) (fun H => by
    change (H.point.sheafFiber (A := Type)).IsLeftAdjoint ∧
      PreservesFiniteLimits (H.point.sheafFiber (A := Type))
    exact ⟨inferInstance, inferInstance⟩)

def fullyFaithful : realize.FullyFaithful :=
  CategoryTheory.Functor.FullyFaithful.ofCompFaithful (G := isInverseImage.ι) fibersFullyFaithful

instance : realize.EssSurj where
  mem_essImage F := by
    let _ : F.obj.IsLeftAdjoint := F.property.1
    let _ : PreservesFiniteLimits F.obj := F.property.2
    obtain ⟨H, ⟨e⟩⟩ := exists_model F.obj
    exact ⟨H, ⟨isInverseImage.isoMk e⟩⟩

/-- Classification in the convention where morphisms go in the
direction of the natural transformations of inverse images. -/
def classification : RankGroup ≌ InverseImage :=
  letI : realize.IsEquivalence := { full := fullyFaithful.full, faithful := fullyFaithful.faithful }
  realize.asEquivalence

end Geometric
end ArithmeticTensor.ArithmeticSite
