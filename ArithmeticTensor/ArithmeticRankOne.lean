module

public import ArithmeticTensor.ArithmeticGeometric

/-!
# Abstract ordered rank-one groups

Use the intrinsic rank-one condition for nonzero ordered abelian groups:
every two elements are commensurable. A choice of positive unit gives
an order-preserving embedding into the rationals. This justifies the
concrete rational model without assuming a classification of such groups.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ArithmeticSite

/-- No rational embedding is part of the data. In a nonzero torsion-free
group the rank-one condition is commensurability with every nonzero u. -/
structure OrderedRankOne where
  obj : Type
  [add : AddCommGroup obj]
  [order : LinearOrder obj]
  [ordered : IsOrderedAddMonoid obj]
  [nonzero : Nontrivial obj]
  commensurable (x u : obj) (hu : u ≠ 0) : ∃ n m : ℤ, n ≠ 0 ∧ n • x = m • u

attribute [instance] OrderedRankOne.add OrderedRankOne.order OrderedRankOne.ordered
  OrderedRankOne.nonzero

namespace OrderedRankOne

variable {A B : OrderedRankOne} {u : A.obj} (hu : 0 < u)
include hu

theorem denominator (x : A.obj) : ∃ n m : ℤ, 0 < n ∧ n • x = m • u := by
  obtain ⟨n, m, hn, h⟩ := A.commensurable x u hu.ne'
  rcases hn.lt_or_gt with hneg | hpos
  · exact ⟨-n, -m, neg_pos.mpr hneg, by rw [neg_smul, neg_smul, h]⟩
  · exact ⟨n, m, hpos, h⟩

def ratio (hu : 0 < u) (x : A.obj) : ℚ :=
  ((denominator hu x).choose_spec.choose : ℚ) / ((denominator hu x).choose : ℚ)

theorem ratio_eq (x : A.obj) {n m : ℤ} (hn : 0 < n) (h : n • x = m • u) :
    ratio hu x = (m : ℚ) / n := by
  let d := (denominator hu x).choose
  let a := (denominator hu x).choose_spec.choose
  have hd : 0 < d := (denominator hu x).choose_spec.choose_spec.1
  have ha : d • x = a • u := (denominator hu x).choose_spec.choose_spec.2
  have hm : a * n = m * d := by
    apply (show StrictMono (fun k : ℤ => k • u) from
      fun _ _ hlt => zsmul_lt_zsmul_left hu hlt).injective
    change (a * n) • u = (m * d) • u
    rw [mul_comm a, mul_comm m, mul_smul, mul_smul, ← ha, ← h, smul_smul, smul_smul,
      mul_comm n]
  apply (div_eq_div_iff (Int.cast_ne_zero.mpr hd.ne') (Int.cast_ne_zero.mpr hn.ne')).mpr
  rw [← Int.cast_mul, ← Int.cast_mul, hm]

theorem ratio_add (x y : A.obj) : ratio hu (x + y) = ratio hu x + ratio hu y := by
  obtain ⟨d, a, hd, ha⟩ := denominator hu x
  obtain ⟨e, b, he, hb⟩ := denominator hu y
  have h : (d * e) • (x + y) = (a * e + d * b) • u := by
    rw [smul_add, add_smul, mul_smul d e y, hb, mul_smul d b, mul_comm d e, mul_smul,
      ha, mul_comm a e, mul_smul]
  rw [ratio_eq hu _ (mul_pos hd he) h, ratio_eq hu x hd ha, ratio_eq hu y he hb,
    div_add_div _ _ (Int.cast_ne_zero.mpr hd.ne') (Int.cast_ne_zero.mpr he.ne')]
  simp only [Int.cast_mul, Int.cast_add]

def embedding (hu : 0 < u) : A.obj →+ ℚ := AddMonoidHom.mk' (ratio hu) (ratio_add hu)

theorem embedding_pos (x : A.obj) (hx : 0 < x) : 0 < embedding hu x := by
  obtain ⟨n, m, hn, h⟩ := denominator hu x
  have hm : 0 < m := (zsmul_lt_zsmul_iff_left hu).mp (by
    rw [zero_smul, ← h]
    exact zsmul_pos hx hn)
  change 0 < ratio hu x
  rw [ratio_eq hu x hn h]
  exact div_pos (Int.cast_pos.mpr hm) (Int.cast_pos.mpr hn)

theorem embedding_strict : StrictMono (embedding hu) := by
  intro x y h
  have he := embedding_pos hu (y - x) (sub_pos.mpr h)
  rwa [map_sub, sub_pos] at he

theorem embedding_unit : embedding hu u = 1 := by
  change ratio hu u = 1
  rw [ratio_eq hu u (show (0 : ℤ) < 1 by decide) (m := 1) rfl, Int.cast_one, div_one]

omit hu in
theorem rational_model (A : OrderedRankOne) :
    ∃ H : RankGroup, Nonempty (A.obj ≃+o H.carrier) := by
  obtain ⟨u, hu⟩ := (exists_zero_lt : ∃ u : A.obj, 0 < u)
  let f := embedding hu
  have hs : StrictMono f.rangeRestrict := fun _ _ h => embedding_strict hu h
  let e : A.obj ≃+o f.range :=
    ⟨AddEquiv.ofBijective f.rangeRestrict ⟨hs.injective, f.rangeRestrict_surjective⟩,
      fun {_ _} => hs.le_iff_le⟩
  exact ⟨{ carrier := f.range, nonzero := hs.injective.nontrivial }, ⟨e⟩⟩

omit hu

@[ext] structure Hom (A B : OrderedRankOne) where
  hom : A.obj →+ B.obj
  strict : StrictMono hom

instance : Category OrderedRankOne where
  Hom := Hom
  id _ := ⟨AddMonoidHom.id _, strictMono_id⟩
  comp f g := ⟨g.hom.comp f.hom, g.strict.comp f.strict⟩

def iso (e : A.obj ≃+o B.obj) : A ≅ B where
  hom := ⟨e.toAddEquiv.toAddMonoidHom, e.strictMono⟩
  inv := ⟨e.symm.toAddEquiv.toAddMonoidHom, e.symm.strictMono⟩
  hom_inv_id := Hom.ext (AddMonoidHom.ext e.symm_apply_apply)
  inv_hom_id := Hom.ext (AddMonoidHom.ext e.apply_symm_apply)

def forgetEmbedding : RankGroup ⥤ OrderedRankOne where
  obj H := { obj := H.carrier, commensurable := RankOne.commensurable }
  map f := ⟨f.hom, f.strict⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : forgetEmbedding.IsEquivalence where
  faithful := {
    map_injective := fun {H K} _ _ h =>
      RankGroup.Hom.ext (congrArg (fun t : forgetEmbedding.obj H ⟶ forgetEmbedding.obj K =>
        t.hom) h) }
  full := { map_surjective := fun {_ _} f => ⟨⟨f.hom, f.strict⟩, rfl⟩ }
  essSurj := {
    mem_essImage := fun A => by
      obtain ⟨H, ⟨e⟩⟩ := rational_model A
      exact ⟨H, ⟨iso e.symm⟩⟩ }

/-- Geometric points in the inverse-image convention. -/
def classification : Geometric.InverseImage ≌ OrderedRankOne :=
  Geometric.classification.symm.trans forgetEmbedding.asEquivalence

/-- Mathlib site points in the opposite (SGA) convention. -/
def siteClassification : SitePointᵒᵖ ≌ OrderedRankOne :=
  ArithmeticSite.classification.symm.trans forgetEmbedding.asEquivalence

end OrderedRankOne
end ArithmeticTensor.ArithmeticSite
