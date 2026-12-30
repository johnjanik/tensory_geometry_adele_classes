module

public import ArithmeticTensor.ScalingClassification
public import ArithmeticTensor.ArithmeticRankOne
public import Mathlib.CategoryTheory.Sums.Basic

/-!
# The two strata of the Scaling Site

The origin remembers the abstract ordered group. Away from zero the
actual image subgroup in the reals is intrinsic. The only possible maps
there are inclusions, and no morphism crosses between the two strata.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ScalingSite

open ArithmeticSite (RankGroup OrderedRankOne)

/-- Nonzero rank-one subgroups of the reals, ordered by actual inclusion. -/
abbrev Embedded := {S : AddSubgroup ℝ // Nontrivial S ∧
  ∀ x u : S, u ≠ 0 → ∃ n m : ℤ, n ≠ 0 ∧ n • x = m • u}

namespace Model

variable {A B : Model}

theorem dichotomy (A : Model) : StrictMono A.value ∨ A.value = 0 := by
  have h := RankOne.dichotomy (RankOne.character A.value A.mono)
  rw [RankOne.restriction_character] at h
  exact h.imp_left A.mono.strictMono_of_injective

theorem zero_iff (f : A ⟶ B) : A.value = 0 ↔ B.value = 0 := by
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := (exists_ne (0 : A.H.carrier))
    apply RankOne.hom_ext (u := f.hom.hom x)
    · rwa [← map_zero f.hom.hom, f.hom.strict.injective.ne_iff]
    · rw [f.comm, hz]
      rfl
  · intro hz
    exact AddMonoidHom.ext (fun x => (f.comm x).symm.trans (DFunLike.congr_fun hz _))

theorem range_le (f : A ⟶ B) : A.value.range ≤ B.value.range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f.hom.hom x, f.comm x⟩

theorem unique (hb : StrictMono B.value) (f g : A ⟶ B) : f = g :=
  Hom.ext (RankGroup.Hom.ext (AddMonoidHom.ext fun x => hb.injective
    ((f.comm x).trans (g.comm x).symm)))

def rangeEquiv (ha : StrictMono A.value) : A.H.carrier ≃+o A.value.range :=
  let hs : StrictMono A.value.rangeRestrict := fun _ _ h => ha h
  ⟨AddEquiv.ofBijective A.value.rangeRestrict
    ⟨hs.injective, A.value.rangeRestrict_surjective⟩, fun {_ _} => hs.le_iff_le⟩

def image (ha : StrictMono A.value) : Embedded := by
  let e := rangeEquiv ha
  refine ⟨A.value.range, e.injective.nontrivial, ?_⟩
  intro x u hu
  have he : e.symm u ≠ 0 := by rwa [← map_zero e.symm, e.symm.strictMono.injective.ne_iff]
  obtain ⟨n, m, hn, h⟩ := RankOne.commensurable (e.symm x) (e.symm u) he
  exact ⟨n, m, hn, e.symm.strictMono.injective (by rw [map_zsmul, map_zsmul, h])⟩

def ofInclusion (ha : StrictMono A.value) (hb : StrictMono B.value)
    (h : A.value.range ≤ B.value.range) : A ⟶ B := by
  let i := AddSubgroup.inclusion h
  have hi : StrictMono i := fun _ _ hlt => hlt
  let e := rangeEquiv hb
  let g := e.symm.toAddEquiv.toAddMonoidHom.comp (i.comp A.value.rangeRestrict)
  have hs : StrictMono g := fun _ _ hlt => e.symm.strictMono (hi (show
    A.value.rangeRestrict _ < A.value.rangeRestrict _ from ha hlt))
  exact ⟨⟨g, hs⟩, fun x => congrArg Subtype.val (e.apply_symm_apply (i (A.value.rangeRestrict x)))⟩

def ofRangeEq (ha : StrictMono A.value) (hb : StrictMono B.value)
    (h : A.value.range = B.value.range) : A ≅ B where
  hom := ofInclusion ha hb h.le
  inv := ofInclusion hb ha h.ge
  hom_inv_id := unique ha _ _
  inv_hom_id := unique hb _ _

end Model

/-- The cone at zero, in rational coordinates. -/
def origin : RankGroup ⥤ Model where
  obj H := ⟨H, 0, fun _ _ _ => le_rfl⟩
  map f := ⟨f, fun _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : origin.Faithful where
  map_injective {H K} _ _ e := congrArg (fun f : origin.obj H ⟶ origin.obj K => f.hom) e

instance : origin.Full where
  map_surjective f := ⟨f.hom, rfl⟩

/-- A zero point requires no choice of embedding as input. -/
abbrev zeroPoints : OrderedRankOne ⥤ Model :=
  OrderedRankOne.forgetEmbedding.asEquivalence.inverse ⋙ origin

namespace Embedded

variable (S : Embedded)

def group : OrderedRankOne where
  obj := S.val
  nonzero := S.property.1
  commensurable := S.property.2

def rational : RankGroup := S.group.rational_model.choose

def coordinates : S.val ≃+o S.rational.carrier :=
  S.group.rational_model.choose_spec.some

def model : Model where
  H := S.rational
  value := S.val.subtype.comp S.coordinates.symm.toAddEquiv.toAddMonoidHom
  mono := fun _ _ h => S.coordinates.symm.strictMono.monotone h

theorem strict : StrictMono S.model.value := fun _ _ h => S.coordinates.symm.strictMono h

theorem range_eq : S.model.value.range = S.val := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact (S.coordinates.symm x).property
  · intro x hx
    exact ⟨S.coordinates ⟨x, hx⟩, congrArg Subtype.val (S.coordinates.symm_apply_apply ⟨x, hx⟩)⟩

theorem ne_zero : S.model.value ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : S.model.H.carrier)
  exact hx (S.strict.injective (by rw [h]; rfl))

end Embedded

def positivePoints : Embedded ⥤ Model where
  obj S := S.model
  map {S T} f := Model.ofInclusion S.strict T.strict
    (by rw [S.range_eq, T.range_eq]; exact leOfHom f)
  map_id S := Model.unique S.strict _ _
  map_comp _ _ := Model.unique (Embedded.strict _) _ _

instance : positivePoints.Faithful where
  map_injective _ := Subsingleton.elim _ _

instance : positivePoints.Full where
  map_surjective {S T} f := by
    have h : S.model.value.range ≤ T.model.value.range := Model.range_le f
    rw [S.range_eq, T.range_eq] at h
    exact ⟨homOfLE (show S ≤ T from h), Model.unique T.strict _ _⟩

def strata : OrderedRankOne ⊕ Embedded ⥤ Model := zeroPoints.sum' positivePoints

theorem no_from_zero (H : OrderedRankOne) (S : Embedded)
    (f : zeroPoints.obj H ⟶ S.model) : False :=
  S.ne_zero ((Model.zero_iff f).mp rfl)

theorem no_to_zero (S : Embedded) (H : OrderedRankOne)
    (f : S.model ⟶ zeroPoints.obj H) : False :=
  S.ne_zero ((Model.zero_iff f).mpr rfl)

instance : strata.Faithful where
  map_injective {X Y} f g h := by
    cases X <;> cases Y
    · exact congrArg ULift.up (zeroPoints.map_injective (a₁ := f.down) (a₂ := g.down) h)
    · exact (hom_inl_inr_false _ _ f).elim
    · exact (hom_inr_inl_false _ _ f).elim
    · exact congrArg ULift.up (positivePoints.map_injective (a₁ := f.down) (a₂ := g.down) h)

instance : strata.Full where
  map_surjective {X Y} f := by
    cases X with
    | inl H =>
      cases Y with
      | inl K =>
        obtain ⟨g, hg⟩ := zeroPoints.map_surjective (X := H) (Y := K) f
        exact ⟨ULift.up g, hg⟩
      | inr S => exact (no_from_zero H S f).elim
    | inr S =>
      cases Y with
      | inl H => exact (no_to_zero S H f).elim
      | inr T =>
        obtain ⟨g, hg⟩ := positivePoints.map_surjective (X := S) (Y := T) f
        exact ⟨ULift.up g, hg⟩

instance : strata.EssSurj where
  mem_essImage A := by
    rcases A.dichotomy with ha | ha
    · let S := Model.image ha
      exact ⟨Sum.inr S, ⟨Model.ofRangeEq S.strict ha S.range_eq⟩⟩
    · obtain ⟨H, v, hv⟩ := A
      change v = 0 at ha
      subst v
      let e := OrderedRankOne.forgetEmbedding.asEquivalence
      exact ⟨Sum.inl (e.functor.obj H), ⟨origin.mapIso (e.unitIso.app H).symm⟩⟩

instance : strata.IsEquivalence := {}

/-- The classification on objects and all maps of points, oriented as
natural transformations between their inverse images. -/
def siteClassification : (OrderedRankOne ⊕ Embedded) ≌ SitePointᵒᵖ :=
  strata.asEquivalence.trans classification

end ArithmeticTensor.ScalingSite
