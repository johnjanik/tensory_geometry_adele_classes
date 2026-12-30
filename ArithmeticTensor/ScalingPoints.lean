module

public import ArithmeticTensor.ScalingStrata

/-!
# The point functors and their symmetries (pages 4–5)

These formulas hold on arbitrary opens, in particular on intervals.
They also identify the action of every site arrow on the indicated sets.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ScalingSite

open ArithmeticSite (RankGroup OrderedRankOne)
open Opposite

namespace Embedded

variable (S : Embedded) {U V : Domain}

abbrev sections (U : Domain) := {t : Ray // (t : ℝ) ∈ S.val ∧ 0 < t ∧ t ∈ U.opens}

def toSection (U : Domain) (x : S.model.fiber.obj U) : S.sections U :=
  ⟨S.model.place x.val, (S.coordinates.symm x.val.elem).property, by
    change (0 : ℝ) < S.model.value x.val.elem
    rw [← map_zero S.model.value]
    exact S.strict x.val.elem_pos, x.property⟩

theorem section_bijective (U : Domain) : Function.Bijective (S.toSection U) := by
  constructor
  · intro x y h
    have he := S.strict.injective (a₁ := x.val.elem) (a₂ := y.val.elem)
      (congrArg (fun t : S.sections U => (t.val : ℝ)) h)
    exact Subtype.ext (RankGroup.Positive.ext (congrArg (fun z : S.model.H.carrier => (z : ℚ)) he))
  · rintro ⟨t, ht, hp, hu⟩
    have hr : (t : ℝ) ∈ S.model.value.range := by rw [S.range_eq]; exact ht
    obtain ⟨x, hx⟩ := hr
    have hpos : 0 < x := S.strict.lt_iff_lt.mp (by rw [hx, map_zero]; exact hp)
    let a : S.model.H.Positive := ⟨x, x.property, hpos⟩
    have he : S.model.place a = t := NNReal.coe_injective hx
    exact ⟨⟨a, by rw [he]; exact hu⟩, Subtype.ext he⟩

/-- The positive fiber is exactly the intersection of the open with
the positive part of the given real subgroup. -/
def fiberEquiv (U : Domain) : S.model.point.fiber.obj U ≃ S.sections U :=
  Equiv.ofBijective _ (S.section_bijective U)

theorem fiberEquiv_map (f : U ⟶ V) (x : S.model.point.fiber.obj U) :
    (S.fiberEquiv V (S.model.point.fiber.map f x)).val =
      dil f.n (S.fiberEquiv U x).val :=
  S.model.place_times f.n x.val

theorem hom_iff (T : Embedded) :
    Nonempty (T.model.point ⟶ S.model.point) ↔ S.val ≤ T.val := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨g, -⟩ := Model.points.map_surjective (X := S.model) (Y := T.model) f.op
    have h := Model.range_le g
    rwa [S.range_eq, T.range_eq] at h
  · intro h
    exact ⟨(Model.points.map (positivePoints.map (homOfLE (show S ≤ T from h)))).unop⟩

theorem iso_iff (T : Embedded) :
    Nonempty (S.model.point ≅ T.model.point) ↔ S = T := by
  constructor
  · rintro ⟨e⟩
    exact Subtype.ext (le_antisymm ((S.hom_iff T).mp ⟨e.inv⟩) ((T.hom_iff S).mp ⟨e.hom⟩))
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- All endomorphisms, even without invertibility, are identities. -/
theorem end_eq_id (f : S.model.point ⟶ S.model.point) : f = 𝟙 _ := by
  obtain ⟨g, hg⟩ := Model.points.map_surjective (X := S.model) (Y := S.model) f.op
  rw [Model.unique S.strict g (𝟙 _), Model.points.map_id] at hg
  exact congrArg Quiver.Hom.unop hg.symm

theorem aut_subsingleton : Subsingleton (Aut S.model.point) :=
  ⟨fun f g => Aut.ext (Iso.ext ((S.end_eq_id f.asIso.hom).trans
    (S.end_eq_id g.asIso.hom).symm))⟩

end Embedded

namespace Zero

variable (H K : OrderedRankOne) {U V : Domain}

abbrev model := zeroPoints.obj H

def coords : H.obj ≃+o (model H).H.carrier :=
  let e := (OrderedRankOne.forgetEmbedding.asEquivalence.counitIso.app H).symm
  { toFun := e.hom.hom
    invFun := e.inv.hom
    left_inv := fun x => congrArg (fun f : H ⟶ H => f.hom x) e.hom_inv_id
    right_inv := fun x => congrArg (fun f => OrderedRankOne.Hom.hom f x) e.inv_hom_id
    map_add' := map_add e.hom.hom
    map_le_map_iff' := e.hom.strict.le_iff_le }

theorem place_eq (x : (model H).H.Positive) : (model H).place x = 0 := rfl

theorem empty (hu : 0 ∉ U.opens) : IsEmpty ((model H).point.fiber.obj U) :=
  ⟨fun x => hu x.property⟩

/-- At an open containing zero the whole abstract cone survives. -/
def fiberEquiv (hu : 0 ∈ U.opens) :
    (model H).point.fiber.obj U ≃ {x : H.obj // 0 < x} where
  toFun x := ⟨(coords H).symm x.val.elem, by
    rw [← map_zero (coords H).symm]
    exact (coords H).symm.strictMono x.val.elem_pos⟩
  invFun x :=
    ⟨⟨coords H x.val, (coords H x.val).property, show 0 < coords H x.val by
      rw [← map_zero (coords H)]
      exact (coords H).strictMono x.property⟩, hu⟩
  left_inv x := Subtype.ext (RankGroup.Positive.ext
    (congrArg (fun z : (model H).H.carrier => (z : ℚ)) ((coords H).apply_symm_apply x.val.elem)))
  right_inv x := Subtype.ext ((coords H).symm_apply_apply x.val)

theorem fiberEquiv_map (f : U ⟶ V) (hu : 0 ∈ U.opens) (hv : 0 ∈ V.opens)
    (x : (model H).point.fiber.obj U) :
    (fiberEquiv H hv ((model H).point.fiber.map f x)).val =
      (f.n : ℕ) • (fiberEquiv H hu x).val := by
  change (coords H).symm (x.val.times f.n).elem = (f.n : ℕ) • (coords H).symm x.val.elem
  rw [RankGroup.Positive.elem_times, map_nsmul]

def siteMap (f : H ⟶ K) : (model H).fiber ⟶ (model K).fiber :=
  Model.transform (zeroPoints.map f)

theorem siteMap_apply (f : H ⟶ K) (hu : 0 ∈ U.opens) (x : (model H).point.fiber.obj U) :
    (fiberEquiv K hu ((siteMap H K f).app U x)).val = f.hom (fiberEquiv H hu x).val := by
  let e := OrderedRankOne.forgetEmbedding.asEquivalence
  exact congrArg (fun g : (e.inverse ⋙ e.functor).obj H ⟶ K => g.hom x.val.elem)
    (e.counitIso.hom.naturality f)

def orderIsoEquiv : (H.obj ≃+o K.obj) ≃ (H ≅ K) :=
    { toFun := OrderedRankOne.iso
      invFun := fun i =>
        { toFun := i.hom.hom
          invFun := i.inv.hom
          left_inv := fun x => congrArg (fun f : H ⟶ H => f.hom x) i.hom_inv_id
          right_inv := fun x => congrArg (fun f : K ⟶ K => f.hom x) i.inv_hom_id
          map_add' := map_add i.hom.hom
          map_le_map_iff' := i.hom.strict.le_iff_le }
      left_inv := fun _ => OrderAddMonoidIso.ext (fun _ => rfl)
      right_inv := fun _ => Iso.ext (OrderedRankOne.Hom.ext (AddMonoidHom.ext fun _ => rfl)) }

/-- Order isomorphisms are exactly the isomorphisms between zero points. -/
def isoEquiv : (H.obj ≃+o K.obj) ≃ ((model K).point ≅ (model H).point) :=
  (orderIsoEquiv H K).trans ((Functor.FullyFaithful.ofFullyFaithful (zeroPoints ⋙ Model.points)).isoEquiv.trans
    { toFun := fun i => i.unop
      invFun := fun i => i.op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

def autEquiv : Aut H ≃* Aut (op (model H).point) :=
  (Functor.FullyFaithful.ofFullyFaithful (zeroPoints ⋙ Model.points)).autMulEquivOfFullyFaithful H

end Zero
end ArithmeticTensor.ScalingSite
