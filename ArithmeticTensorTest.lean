module

import ArithmeticTensor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.Field.ZMod
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! # Regression checks for the free tropical coalgebra and reconstruction -/

open ArithmeticTensor MaxTropical
open scoped ArithmeticTensor

-- Check the manuscript's max-plus convention, including both identities.
example (x y : TropicalReal) : untrop (x + y) = max (untrop x) (untrop y) := untrop_add _ _
example (x y : TropicalReal) : untrop (x * y) = untrop x + untrop y := untrop_mul _ _
example : untrop (0 : TropicalReal) = ⊥ := untrop_zero
example : untrop (1 : TropicalReal) = 0 := untrop_one

-- Empty and infinite sets of labels.
example (v : Empty →₀ TropicalReal) : ¬ IsGroupLikeElem TropicalReal v := by
  intro h
  obtain ⟨i, _, _⟩ := (tropical_groupLike_iff v).mp h
  exact nomatch i

example (i : ℕ) : IsGroupLikeElem TropicalReal (Finsupp.single i (1 : TropicalReal)) :=
  isGroupLikeElem_single TropicalReal i

-- A single label with the wrong coefficient fails the counit test.
example (w : TropicalReal) (hw : w ≠ 1) :
    ¬ IsGroupLikeElem TropicalReal (Finsupp.single (0 : ℕ) w) := by
  intro h
  exact hw (by simpa using h.counit_eq_one)

-- Two distinct labels give a mixed term, even with idempotent addition.
example : ¬ IsGroupLikeElem TropicalReal
    (Finsupp.single (0 : ℕ) (1 : TropicalReal) + Finsupp.single 1 1) := by
  intro h
  have hm := mul_coeff_eq_zero_of_comul h.comul_eq_tmul_self Nat.zero_ne_one
  simp at hm

-- A regular arrow acts by its multiplier on each label, in the indicated order.
open CategoryTheory in
example {X G : Type*} [TopologicalSpace X] [T0Space X] [Group G] [MulAction G X]
    {x y : X} (f : ActionCategory.objEquiv G X x ⟶ ActionCategory.objEquiv G X y) (g : G) :
    (regularTransportEquiv TropicalReal G x y f).val (Finsupp.single g 1) =
      Finsupp.single (f.hom * g) 1 := by
  rw [regularTransportEquiv_apply, leftShift, relabel_single]

noncomputable section Reconstruction

open CategoryTheory NumberField
open scoped NumberField.AdeleRing

variable {K : Type} [Field K] [NumberField K]

-- Check the actual Mathlib structures available to downstream users.
example : SymmetricCategory (AdeleSheaf K) := inferInstance
example (a : 𝔸[K]) : (adeleFiber a).Monoidal := inferInstance
example (a : 𝔸[K]) : (adeleFiber a).Braided := inferInstance

-- A multiplication arrow induces a monoidal isomorphism on the entire category.
example (a : 𝔸[K]) (k : Kˣ) :
    (ESheaf.shiftIso (adeleScalars K) k (x := a) rfl).hom.IsMonoidal :=
  (ESheaf.isTensor_iff_isMonoidal _).mp (ESheaf.shift_isTensor _ _ _)

-- No monoidal isomorphism takes the zero fiber to a nonzero adèle.
example (a : 𝔸[K]) (ha : a ≠ 0) :
    IsEmpty {η : adeleFiber (0 : 𝔸[K]) ≅ adeleFiber a // η.hom.IsMonoidal} := by
  constructor
  intro η
  obtain ⟨k, hk⟩ := adeleMonoidalReconstruction 0 a η
  exact ha (hk.symm.trans (smul_zero k))

end Reconstruction

noncomputable section ToposTests

open CategoryTheory ArithmeticTensor.Topos

-- No separation, spatiality or tensor presentation hypotheses on a site.
example {D : Type} [Category.{0} D] {J : GrothendieckTopology D}
    (O : Scalars (Sheaf J (Type))) (p q : GrothendieckTopology.Point.{0} J)
    (χ : (p.sheafFiber (A := Type)).obj O.obj →+* TropicalReal)
    (ψ : (q.sheafFiber (A := Type)).obj O.obj →+* TropicalReal) :
    (sitePoint O p χ).TensorIso (sitePoint O q ψ) ≃
      {α : p.sheafFiber (A := Type) ≅ q.sheafFiber // ∀ a, ψ (α.hom.app O.obj a) = χ a} :=
  tropicalSiteReconstruction O p q χ ψ

section
variable {C : Type*} [Category.{0} C] [Limits.HasFiniteLimits C] {O : Scalars C}
  (p q : Point O TropicalReal)

-- The recovered map on the underlying topos determines every component.
example (η : p.TensorIso q) (M : SMod O) (x : p.inv.obj M.obj) :
    Point.component η.val.hom M (p.germ M x) =
      q.germ M (((tropicalReconstruction p q) η).val.hom.app M.obj x) :=
  Point.reconstruction_germ MaxTropical.add_self η M x

variable [MonoidalCategory (SMod O)] [TensorPresentation O]

example : p.omega.Monoidal := inferInstance
example [BraidedCategory (SMod O)] [TensorSymmetry O] : p.omega.Braided := inferInstance

example : {η : p.omega ≅ q.omega // η.hom.IsMonoidal} ≃
    {α : p.inv ≅ q.inv // ∀ a, q.χ (α.hom.app O.obj a) = p.χ a} :=
  Point.monoidalReconstruction p q MaxTropical.add_self

end

-- On the topos of sets an isomorphism of the identity functor fixes
-- every element by naturality for constant functions.
namespace SetExample

def functions (A U : Type) : (U ⟶ A) ≃ (U → A) where
  toFun f := f
  invFun f := ↾f
  left_inv _ := rfl
  right_inv _ := rfl

def constants (A : Type) [CommSemiring A] : Scalars Type where
  obj := A
  ring U := (functions A U).commSemiring
  pre_zero _ := rfl
  pre_one _ := rfl
  pre_add _ _ _ := rfl
  pre_mul _ _ _ := rfl

variable {A : Type} [CommSemiring A]

def evalId (A : Type) [CommSemiring A] :
    (𝟭 Type).obj (constants A).obj →+* A where
  toFun a := a
  map_zero' := (Scalars.eval_zero (𝟭 Type) (constants A) ()).symm
  map_one' := (Scalars.eval_one (𝟭 Type) (constants A) ()).symm
  map_add' a b := (Scalars.eval_add (𝟭 Type) (O := constants A) ()
    (↾fun _ => a) (↾fun _ => b)).symm
  map_mul' a b := (Scalars.eval_mul (𝟭 Type) (O := constants A) ()
    (↾fun _ => a) (↾fun _ => b)).symm

def setPoint (χ : A →+* TropicalReal) : Point (constants A) TropicalReal where
  inv := 𝟭 Type
  χ := χ.comp (evalId A)

theorem iso_iff (χ ψ : A →+* TropicalReal) :
    Nonempty ((setPoint χ).TensorIso (setPoint ψ)) ↔ χ = ψ := by
  constructor
  · rintro ⟨η⟩
    obtain ⟨α, ha⟩ := tropicalReconstruction _ _ η
    ext a
    have he : α.hom.app A a = a := α.hom.naturality_apply (↾fun _ : A => a) a
    exact (ha a).symm.trans (congrArg ψ he)
  · rintro rfl
    exact ⟨(tropicalReconstruction _ _).symm (Point.identity _)⟩

end SetExample
end ToposTests

section RankOneTests

open RankOne

example (H : AddSubgroup ℚ) : Subsingleton (stabilizer (inclusion H)) :=
  inclusion_subsingleton H

-- Multiplication by two moves 1 at the Boolean point with H = ℚ.
example : Nontrivial (stabilizer (boolean ⊤)) := by
  let r : scales ⊤ := ⟨Units.mk0 2 (by decide), by
    exact ⟨show (0 : ℚ) < 2 by decide, fun _ => by simp⟩⟩
  have hr : r ≠ 1 := by
    intro h
    have : (2 : ℚ) = 1 := congrArg (fun a : scales ⊤ => (a.val : ℚ)) h
    exact (by decide : (2 : ℚ) ≠ 1) this
  let e := booleanScales ⊤
  exact ⟨e r |>.toAdd, (e 1).toAdd, fun h => hr (e.injective (Multiplicative.toAdd.injective h))⟩

end RankOneTests

noncomputable section ArithmeticSiteTests

open CategoryTheory ArithmeticSite

-- Check both morphism conventions and the intrinsic group presentation.
example : SitePointᵒᵖ ≌ OrderedRankOne := OrderedRankOne.siteClassification
example : Geometric.InverseImage ≌ OrderedRankOne := OrderedRankOne.classification

example (F : Sets ⥤ Type) [F.IsLeftAdjoint] [Limits.PreservesFiniteLimits F] :
    ∃ H : RankGroup, Nonempty (H.point.sheafFiber (A := Type) ≅ F) :=
  Geometric.exists_model F

-- Natural isomorphisms on all sheaves, in the direction used by the manuscript.
example (H K : RankGroup) : (H.carrier ≃+o K.carrier) ≃
    (H.point.sheafFiber (A := Type) ≅ K.point.sheafFiber) :=
  inverseImageIso H K

example (H : RankGroup) :
    (H.point.sheafFiber (A := Type)).obj scalars.obj ≃+* MaxPlus H.carrier :=
  H.stalkEquiv

-- The sign of a finite integer matters. A negative integer gives a negative element.
example (H : RankGroup) (x : H.Positive) :
    H.stalkEquiv (H.stage x (trop ((-1 : ℤ) : WithBot ℤ))) = RankOne.finite (-x.elem) := by
  rw [RankGroup.stalkEquiv_germ, RankGroup.evaluate_finite, neg_one_smul]
  rfl

example (x y : Valued) : x.point.TensorIso y.point ≃
    {u : x.H.carrier ≃+o y.H.carrier //
      ∀ a, y.χ ((RankGroup.ofOrderIso u).hom.onMax a) = x.χ a} :=
  x.reconstruction y

-- At the Boolean point the negative exponent gives the reciprocal scale.
example (p : ℕ) (hp : p.Prime) :
    ((Valued.booleanTensorAut (ArithmeticSite.Prime.model p)
      (ArithmeticSite.Prime.booleanAut hp (Multiplicative.ofAdd (-1)))).val : ℚ) = (p : ℚ)⁻¹ := by
  rw [ArithmeticSite.Prime.booleanAut_scale, zpow_neg_one]

example (p : ℕ) :
    Subsingleton (Aut (Valued.inclusion (ArithmeticSite.Prime.model p)).fiber) :=
  ArithmeticSite.Prime.inclusionAut p

end ArithmeticSiteTests

noncomputable section ScalingSiteTests

open CategoryTheory ScalingSite
open ArithmeticSite (OrderedRankOne)

-- These are equivalences with all morphisms, including proper inclusions.
example : (OrderedRankOne ⊕ Embedded) ≌ SitePointᵒᵖ := siteClassification
example : (OrderedRankOne ⊕ Embedded) ≌ SiteGeometry.InverseImage topology :=
  Geometric.classification

example (P : Sets ⥤ Type) [P.IsLeftAdjoint] [Limits.PreservesFiniteLimits P] :
    (∃ H : OrderedRankOne, Nonempty (Zero.inverseImage H ≅ P)) ∨
      ∃ S : Embedded, Nonempty (S.inverseImage ≅ P) :=
  Geometric.cases P

-- The empty cover forces the fiber over the empty open to be empty.
example (p : SitePoint) : IsEmpty (p.fiber.obj ⟨⊥⟩) := by
  constructor
  intro x
  obtain ⟨t, ht⟩ := lives_nonempty p (push p ⟨⊥⟩ x) (U := ⟨⊥⟩) ⟨x, rfl⟩
  exact ht

example (S : Embedded) (U : Domain) :
    S.model.point.fiber.obj U ≃ {t : Ray // (t : ℝ) ∈ S.val ∧ 0 < t ∧ t ∈ U.opens} :=
  S.fiberEquiv U

example (H : OrderedRankOne) (U : Domain) (hu : 0 ∉ U.opens) :
    IsEmpty ((Zero.model H).point.fiber.obj U) := Zero.empty H hu

example (H : OrderedRankOne) :
    (Zero.model H).point.fiber.obj whole ≃ {x : H.obj // 0 < x} :=
  Zero.fiberEquiv H (U := whole) trivial

example (S T : Embedded) : Nonempty (S.inverseImage ⟶ T.inverseImage) ↔ S.val ≤ T.val :=
  S.inverseImageHom_iff T

example (S T : Embedded) : Nonempty (S.inverseImage ≅ T.inverseImage) ↔ S = T :=
  S.inverseImageIso_iff T

example (S : Embedded) : Subsingleton (Aut S.inverseImage) := S.inverseImageAut

example (H K : OrderedRankOne) : (H.obj ≃+o K.obj) ≃ (Zero.inverseImage H ≅ Zero.inverseImage K) :=
  Zero.inverseImageIso H K

example (H : OrderedRankOne) (S : Embedded) :
    IsEmpty (Zero.inverseImage H ⟶ S.inverseImage) ∧ IsEmpty (S.inverseImage ⟶ Zero.inverseImage H) :=
  ⟨Geometric.no_from_zero H S, Geometric.no_to_zero S H⟩

-- A character over the tropical base is unique and loses slope information.
example (A : Model) :
    ∃! χ : A.stalk scalars.obj →+* TropicalReal, A.FixesConstants χ :=
  A.existsUnique_character

example (A : Model) : ¬ Function.Injective A.character := A.character_not_injective

example : Core (OrderedRankOne ⊕ Embedded) ≌ Valued := Valued.classification

example (S : Embedded) : Subsingleton (Aut S.model.evaluated) := S.tensorAut

example (H : OrderedRankOne) : Aut (Zero.model H).evaluated ≃* Aut H := Zero.tensorAut H

example (H K : OrderedRankOne) :
    (Zero.model H).valued.TensorIso (Zero.model K).valued ≃ (H.obj ≃+o K.obj) :=
  Zero.tensorIso H K

example (S T : Embedded) : Nonempty (S.model.valued.TensorIso T.model.valued) ↔ S = T :=
  S.tensorIso_iff T

example (H : OrderedRankOne) (S : Embedded) :
    IsEmpty ((Zero.model H).valued.TensorIso S.model.valued) := no_mixed_tensorIso H S

-- The two semiring isomorphisms refer to the inverse image of the actual sheaf.
example (S : Embedded) : S.inverseImage.obj scalars.obj ≃+* slopeGerms S.val :=
  S.stalkEquiv

example (H : OrderedRankOne) :
    (Zero.inverseImage H).obj scalars.obj ≃+* MaxPlus (ℝ ×ₗ H.obj) :=
  Zero.stalkEquiv H

-- The label rescales the variable and hence every integral slope.
example (S : Embedded) (x : S.model.H.Positive) (a : ℝ) (k : ℤ) :
    (S.stalkEquiv (S.model.stage x (chartLine a k))).val =
      (↑(line a (k * (S.model.place x : ℝ))) : AtOne) :=
  S.stalkEquiv_affine x a k

example (S : Embedded) (s : S.model.stalk scalars.obj) :
    (S.stalkEquiv s).val.value = S.model.character s :=
  S.atOne_stalkEquiv s

example (H : OrderedRankOne) (s : (Zero.model H).stalk scalars.obj) :
    LexScalar.project H.obj (Zero.stalkEquiv H s) = (Zero.model H).character s :=
  Zero.project_stalkEquiv H s

-- Tropical zero is the extra bottom element in both presentations.
example (S : Embedded) : S.slopeEquiv 0 = ⊥ := by
  apply (SlopeData.equiv S.val).injective
  exact ((SlopeData.equiv S.val).apply_symm_apply (S.stalkEquiv 0)).trans (map_zero S.stalkEquiv)

example (H : OrderedRankOne) : Zero.stalkEquiv H 0 = trop (⊥ : WithBot (ℝ ×ₗ H.obj)) :=
  map_zero _

-- A tie at 1 retains both outer slopes. At 0 only the larger slope survives.
example (a l r : ℝ) (h : l ≤ r) :
    AtOne.corner a l l + AtOne.corner a r r = AtOne.corner a l r := by
  rw [AtOne.corner_add_same a le_rfl le_rfl, min_eq_left h, max_eq_right h]

example (H : OrderedRankOne) (x : (Zero.model H).H.Positive) (a : ℝ) :
    Zero.stalkEquiv H ((Zero.model H).stage x (chartLine a (-1))) =
      LexScalar.finite a (-Zero.label H x) := by
  rw [Zero.stalkEquiv_line, neg_one_smul]

example (H : OrderedRankOne) (x : (Zero.model H).H.Positive) (a : ℝ) :
    Zero.stalkEquiv H ((Zero.model H).stage x (chartLine a 0 + chartLine a 1)) =
      LexScalar.finite a (Zero.label H x) := by
  rw [map_add, map_add, Zero.stalkEquiv_line, Zero.stalkEquiv_line, zero_smul, one_smul,
    LexScalar.add_same, max_eq_right (Zero.label_pos H x).le]

-- A map of zero points changes the slope by the ordered group embedding.
example (H K : OrderedRankOne) (f : H ⟶ K) (x : (Zero.model H).H.Positive) (a : ℝ) (k : ℤ) :
    Zero.stalkEquiv K ((Zero.inverseImageHom H K f).app scalars.obj
      ((Zero.model H).stage x (chartLine a k))) =
      LexScalar.finite a (k • f.hom (Zero.label H x)) := by
  rw [Zero.stalkEquiv_natural, Zero.stalkEquiv_line, LexScalar.mapSlope_finite, map_zsmul]

end ScalingSiteTests

noncomputable section FiniteFreeTests

open CategoryTheory FiniteFree

-- Empty bases are allowed, and a row cannot have two active entries.
example (A : Matrix Empty Empty TropicalReal) : IsUnit A := by
  rw [show A = 1 from Matrix.ext fun i => nomatch i]
  exact isUnit_one

example : ¬ IsUnit (Matrix.of fun _ _ : Bool => (1 : TropicalReal)) := by
  intro h
  obtain ⟨⟨p,w⟩,e⟩ := ((isUnit_iff_monomial _).mp h).exists
  have a := congrFun₂ e (p true) false
  simp [mono_apply] at a

example (p : Equiv.Perm (Fin 3)) (w : Fin 3 → ℝ) :
    IsUnit (mono p (fun i => valT (w i))) :=
  mono_isUnit p (fun i => unitT (w i))

-- The gauge specializes to the identity. The tensor formulas also
-- have Mathlib symmetric monoidal instances.
example (X : ScalingFree) : (scaling.diag X (scaling.basis X)).map scaling.red = 1 :=
  scaling.gauge_red X

example (X : ScalingFree) : Presheaf.IsSheaf ScalingSite.topology (FiniteFree.Scaling.sections X) :=
  FiniteFree.Scaling.isSheaf X

example (X Y : ScalingFree) : Nonempty ((X ⟶ Y) ≃ FiniteFree.Scaling.LinearMaps X Y) :=
  ⟨FiniteFree.Scaling.linearMaps X Y⟩

example : SymmetricCategory ArithmeticFree := inferInstance
example : SymmetricCategory ScalingFree := inferInstance
example : arithmeticEquivalence.functor.Braided := inferInstance
example : scalingEquivalence.functor.Braided := inferInstance
example : arithmeticFiber.Braided := inferInstance
example : scalingFiber.Braided := inferInstance

example (X : ArithmeticFree) [Unique X.I] :
    Nonempty (X ≅ System.trivial ArithmeticSite.frobenius) := ⟨arithmeticLineIso X⟩

example (X : Rep ℕ+ TropicalReal) (m n : ℕ+) :
    X.rational (incl m * (incl n)⁻¹) * X.A n = X.A m :=
  X.clear_den (by simp)

example (a b : ℝ) (h : a ≠ b) :
    IsEmpty (characterLine (logWeight a) ≅ characterLine (logWeight b)) :=
  ⟨fun e => h ((logLine_iso_iff _ _).mp ⟨e⟩)⟩

example (β : ℝ) (t : ScalingSite.Ray) :
    Global.ev t ((characterLine (logWeight β)).A 1 () ()) = 1 := by
  rw [logLine_matrix]
  simp

-- The product is an abstract group. No regularity condition is imposed
-- on the additive map from the character group to the reals.
example : Nonempty (↥(monoidalAut arithmeticFiber) ≃* Hat) := ⟨arithmeticDual⟩
example : Nonempty (↥(monoidalAut scalingFiber) ≃* Hat × Multiplicative (W ℝ →+ ℝ)) :=
  ⟨scalingDual⟩

example (C : Weighted ℝ) (d : D) :
    (scaling.component (RingHom.id TropicalReal) (scalingDual.symm (rationalPoint d))
      (scaling.model C)).val = C.matrix d := rationalPoint_action d C

end FiniteFreeTests

noncomputable section PlaceTests

open CategoryTheory NumberField ESheaf
open scoped NumberField.AdeleRing TensorProduct

variable {K : Type} [Field K] [NumberField K] (v : Place K) (a : 𝔸[K])

-- Exercise both kinds of completion and the actual projections of an adèle.
example (w : InfinitePlace K) :
    tropicalExp ((Place.infinite w).value a) = ‖a.1 w‖₊ :=
  (Place.infinite w).exp_value a

example (w : FinitePlace K) :
    tropicalExp ((Place.finite w).value a) = ‖a.2 w.maximalIdeal‖₊ :=
  (Place.finite w).exp_value a

example : untrop (v.coordinate 0 (marked v.tensor 0)) = ⊥ := by
  rw [v.tensor_value, map_zero, untrop_zero]

example : untrop (v.coordinate 1 (marked v.tensor 1)) = 0 := by
  rw [v.tensor_value, map_one, untrop_one]

example : v.stabilizer 1 = ⊥ :=
  v.stabilizer_of_ne_zero (by rw [map_one]; exact one_ne_zero)

-- A translation by one at the punctured adèle preserves the marked vector
-- but cannot be the component of a monoidal natural automorphism.
example : v.translations v.punctured (.ofAdd 1) ∈ v.stabilizer v.punctured ∧
    ¬ ∃ η : TensorAut (adeleScalars K) v.punctured,
      (v.comparison v.punctured η).val = v.translations v.punctured (.ofAdd 1) :=
  v.nonextendible v.punctured_ne_zero v.coord_punctured one_ne_zero

example : ¬ Function.Surjective (v.comparison 0) := by
  rw [v.comparison_surjective_iff, map_zero]
  exact not_not.mpr rfl

example : Nonempty (↥(FiniteFree.monoidalAut (adeleFiber a)) ≃* ↥(MulAction.stabilizer Kˣ a)) :=
  ⟨(monoidalAutEquiv (adeleScalars K) a).symm.trans (adeleIsotropy a).symm⟩

variable (A : Type) [CommSemiring A] [Algebra TropicalReal A]

example : v.stabilizerOver A v.punctured = ⊤ :=
  v.stabilizerOver_of_zero A v.coord_punctured

example (w : Place K) (h : w ≠ v) : w.stabilizerOver A v.punctured = ⊥ :=
  w.stabilizerOver_of_ne_zero A (by rw [v.coord_punctured_other h]; exact one_ne_zero)

-- Specialize the general construction to one labelled factor.
example (g : Changes A (fun w : Place K => w.line) a) :
    g ∈ (ESheaf.Word.factor v).stabilizer A (fun w => w.line) a v.tensor ↔
      g v ∈ v.stabilizerOver A a :=
  ESheaf.Word.mem_factor A (fun w : Place K => w.line) a v v.tensor g

-- The same change of basis acts on both copies in a tensor square.
example (E : Unit → AdeleSheaf K)
    (t : unit (adeleScalars K) ⟶ tensor (E ()) (E ())) (g : Changes A E a) :
    g ∈ (ESheaf.Word.prod (.factor ()) (.factor ())).stabilizer A E a t ↔
      let z := splitOver A (E ()) (E ()) a (markedOver A t a)
      TensorProduct.congr (g ()) (g ()) z = z :=
  ESheaf.Word.mem_prod A E a (.factor ()) (.factor ()) t g

-- Mark the local section for every place at once.
example (g : Changes A (fun w : Place K => w.line) a) :
    g ∈ jointStabilizer A (fun w : Place K => w.line) a ESheaf.Word.factor Place.tensor ↔
      ∀ w, g w ∈ w.stabilizerOver A a :=
  mem_jointStabilizer A (fun w : Place K => w.line) a ESheaf.Word.factor Place.tensor g

end PlaceTests

noncomputable section DoubleQuotientTests

open CategoryTheory NumberField RationalAdele
open scoped NumberField.AdeleRing

-- Test the entire displayed chain on page 1, with both kinds of point.
example : Skeleton (Topos.Point ArithmeticSite.scalars TropicalReal) ≃ DoubleQuotient :=
  arithmeticEquiv.symm

example : Skeleton ScalingSite.Valued ≃ DoubleQuotient := scalingEquiv.symm

example (a : 𝔸[ℚ]) :
    pointClasses (toSkeleton (arithmeticPoint a)) = toSkeleton (scalingPoint a) :=
  pointClasses_apply a

example (a b : 𝔸[ℚ]) :
    Nonempty (arithmeticPoint a ≅ arithmeticPoint b) ↔
      ∃ (k : ℚˣ) (u : IntegralUnits), k • a * (integralIdele u : 𝔸[ℚ]) = b :=
  (arithmetic_iso_iff a b).trans (doubleClass_eq a b)

-- The zero adèle has unbounded denominators at every prime and weight zero.
example : (valued 0).H.carrier = ⊤ := subgroup_zero

example : (valued 0).χ = RankOne.boolean (valued 0).H.carrier :=
  (boolean_iff 0).mpr (map_zero arch)

-- A zero real component allows a nonzero finite part.
example (a : FinitePart) :
    (valued (assemble 0 a)).χ = RankOne.boolean (rank a).carrier :=
  (boolean_iff _).mpr (arch_assemble 0 a)

example : ¬ Nonempty (arithmeticPoint 0 ≅ arithmeticPoint 1) := by
  rw [arithmetic_iso_iff, criterion]
  rintro ⟨r, _, h, _⟩
  rw [map_one, map_zero, abs_one, abs_zero, mul_zero] at h
  exact one_ne_zero h

example (q : ℚ) : q ∈ (valued 1).H.carrier ↔ ∃ n : ℤ, (n : ℚ) = q :=
  mem_subgroup_one q

-- Negating the real coordinate alone gives the same point, even for
-- noninvertible finite parts.
example (t : ℝ) (a : FinitePart) :
    doubleClass (assemble t a) = doubleClass (assemble (-t) a) := by
  apply (criterion _ _).mpr
  refine ⟨1, one_pos, ?_, fun q => by rw [one_mul]; rfl⟩
  rw [arch_assemble, arch_assemble, abs_neg, Rat.cast_one, one_mul]

-- Both kinds of tropical fiber forget the finite units. The full fiber detects them.
example (u w : IntegralUnits) :
    Nonempty ((arithmeticPoint (integralIdele u)).TensorIso (arithmeticPoint (integralIdele w))) ∧
    Nonempty ((scalingPoint (integralIdele u)).obj.TensorIso (scalingPoint (integralIdele w)).obj) ∧
    (Nonempty (ESheaf.TensorIso (adeleScalars ℚ) (integralIdele u) (integralIdele w)) ↔ u = w) := by
  have h := (class_integralIdele u).trans (class_integralIdele w).symm
  exact ⟨(arithmetic_tensorIso_iff _ _).mpr h, (scaling_tensorIso_iff _ _).mpr h,
    full_tensorIso_iff u w⟩

end DoubleQuotientTests

noncomputable section FunctionFieldTests

namespace ArithmeticTensor.FunctionAdeles
open CategoryTheory ESheaf

variable {F K : Type} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

example : SymmetricCategory (AdeleSheaf F K) := inferInstance
example (a : AdeleRing F K) : (adeleFiber a).Monoidal := inferInstance
example (a : AdeleRing F K) : (adeleFiber a).Braided := inferInstance

-- Test the monoidal interface on an actual multiplication arrow.
example (a : AdeleRing F K) (k : Kˣ) :
    ((adeleMonoidalReconstruction a (k • a)).symm ⟨k, rfl⟩).val =
      shiftIso (adeleScalars F K) k (x := a) rfl := rfl

example (a : AdeleRing F K) (k : Kˣ) :
    (TensorArrow.chart k a).inverse.multiplier = k⁻¹ := by
  rw [TensorArrow.multiplier_inverse, TensorArrow.multiplier_chart]

-- The local tensor on this nonunit vanishes precisely above infinity.
example (v : Place K) :
    marked (v.tensor F) (finitePart F K) = 0 ↔ v ∈ infinity F K := by
  classical
  rw [v.tensor_zero_iff F, finitePart_apply]
  by_cases h : v ∈ infinity F K <;> simp [h]

example : ¬ (adeleFiniteFiber (finitePart F K)).Faithful := by
  classical
  obtain ⟨v, hv⟩ := infinity_nonempty F K
  exact v.finite_not_faithful_of_zero F (by rw [finitePart_apply, ite_eq_left hv])

example {E H : AdeleLocallyFree F K} {f g : E ⟶ H}
    (h : ∀ x, (adeleFiniteFiber x).map f = (adeleFiniteFiber x).map g) : f = g :=
  adeleFiniteFiber_jointly_faithful h

-- Instantiate both reconstruction interfaces without local field or place hypotheses.
local notation "𝔽" => ZMod 2
local notation "L" => RatFunc 𝔽

example (a b : AdeleRing 𝔽 L) :
    {η : adeleFiber a ≅ adeleFiber b // η.hom.IsMonoidal} ≃ {k : Lˣ // k • a = b} :=
  adeleMonoidalReconstruction a b

example {a b : AdeleRing 𝔽 L} (η : adeleFiber a ≅ adeleFiber b) (h : η.hom.IsMonoidal) :
    ∃! k : Lˣ, ∃ p : k • a = b, η = shiftIso (adeleScalars 𝔽 L) k p :=
  existsUnique_multiplier η h

example : ↥(FiniteFree.monoidalAut (adeleFiber (0 : AdeleRing 𝔽 L))) ≃* Lˣ :=
  monoidalAutZero 𝔽 L

example : finitePart 𝔽 L ≠ 0 ∧ ¬IsUnit (finitePart 𝔽 L) ∧
    Subsingleton (TensorIso (adeleScalars 𝔽 L) (finitePart 𝔽 L) (finitePart 𝔽 L)) :=
  ⟨finitePart_ne_zero _ _, finitePart_not_isUnit _ _, finitePart_aut _ _⟩

example : IsEmpty {η : adeleFiber (0 : AdeleRing 𝔽 L) ≅ adeleFiber (finitePart 𝔽 L) //
    η.hom.IsMonoidal} := by
  constructor
  intro η
  exact (finitePart_not_origin 𝔽 L).false ⟨η.val, (isTensor_iff_isMonoidal _).mpr η.property⟩

example (k : Lˣ) :
    Nonempty (ideleFunctor (principalIdele 𝔽 L k) ≅ ideleFunctor (1 : IdeleGroup 𝔽 L)) :=
  ⟨(principalIdeleIso 𝔽 L k).symm ≪≫ (UnitAction.oneIso L (AdeleRing 𝔽 L)).symm⟩

end ArithmeticTensor.FunctionAdeles

end FunctionFieldTests

noncomputable section AnalyticTests

open CategoryTheory NumberField ArithmeticTensor.Crossed
open scoped ZeroAtInfty NumberField.AdeleRing ENNReal

variable {K : Type} [Field K] [NumberField K]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

example : NonUnitalCStarAlgebra (adeleCrossedProduct K) := inferInstance

example (P : adeleCovariant K H) (k : Kˣ) (f : C₀(𝔸[K], ℂ)) :
    P.op k * P.π f * P.op k⁻¹ = P.π (translate k f) :=
  adeleCovariance P k f

example (k : Kˣ) (f : C₀(𝔸[K], ℂ)) (a : 𝔸[K]) :
    translate k f a = f (algebraMap K 𝔸[K] k.val⁻¹ * a) :=
  adelePullback k f a

example (P : adeleCovariant K H) :
    ∃! ρ : adeleCrossedProduct K →⋆ₙₐ[ℂ] (H →L[ℂ] H),
      ∀ k f, ρ (monomial k f) = P.π f * P.op k :=
  adeleIntegratedForm P

example (ρ : Crossed.Rep Kˣ 𝔸[K] H) (h : Nondegenerate ρ) :
    (Crossed.Rep.recover h).integrated = ρ := Crossed.Rep.integrated_recover h

example (P Q : adeleCovariant K H) (hP : Nondegenerate P.π) (T : H →L[ℂ] H) :
    P.Intertwines Q T ↔ Crossed.Rep.Intertwines P.integrated Q.integrated T :=
  intertwines_iff hP

example : (integrate Kˣ 𝔸[K]).IsEquivalence := inferInstance

example : Covariant ℚˣ 𝔸[ℚ] ≌ Representation ℚˣ 𝔸[ℚ] :=
  adeleRepresentationEquivalence ℚ

example (k l : Kˣ) (f h : C₀(𝔸[K], ℂ)) :
    polynomial (Finsupp.single k f) * polynomial (Finsupp.single l h) =
      monomial (k * l) (f * translate k h) := by
  rw [polynomial_single, polynomial_single, monomial_mul]

example (k : Kˣ) (f : C₀(𝔸[K], ℂ)) :
    star (monomial k f) = monomial k⁻¹ (translate k⁻¹ (star f)) :=
  monomial_star k f

example (P : adeleCovariant K H) (a : Kˣ →₀ C₀(𝔸[K], ℂ)) :
    P.integrated (polynomial a) = ∑ k ∈ a.support, P.π (a k) * P.op k :=
  P.integrated_polynomial a

example (a : Kˣ →₀ C₀(𝔸[K], ℂ)) (k : Kˣ) :
    fourier k (polynomial a) = a k := fourier_polynomial k a

-- The orbit is a singleton here. The regular action still sees every group label.
example [DecidableEq Kˣ] (a : Kˣ →₀ C₀(𝔸[K], ℂ)) (k : Kˣ) :
    (Orbit.regular Kˣ (0 : 𝔸[K])).integrated (polynomial a) (lp.single 2 k⁻¹ 1) 1 = a k 0 :=
  matrix_entry a k 0

example : Nondegenerate (Orbit.regular ℚˣ (0 : 𝔸[ℚ])).integrated :=
  (Pair.integrated_nondegenerate _).mpr (adeleOrbit_nondegenerate ℚ 0)

example : ∃ a b : adeleCrossedProduct ℚ, a * b ≠ b * a :=
  adeleCrossedProduct_noncommutative ℚ

-- Full and reduced norms, including the regular representation at zero.
example : NonUnitalCStarAlgebra (adeleReducedCrossedProduct K) := inferInstance

example : adeleCrossedProduct ℚ ≃⋆ₐ[ℂ] adeleReducedCrossedProduct ℚ :=
  adeleFullReducedEquiv ℚ

example : Isometry (adeleFullReducedEquiv K) := adeleFullReduced_isometry K

example (a : adeleCrossedProduct K) :
    ‖a‖ = ⨆ x : 𝔸[K], ‖(Orbit.regular Kˣ x).integrated a‖ :=
  adeleRegularNorm a

example (a : adeleCrossedProduct K) :
    (adeleFullReducedEquiv K).symm (reduction Kˣ 𝔸[K] a) = a :=
  fullReducedEquiv_symm_reduction a

example (k : Kˣ) (f : C₀(𝔸[K], ℂ)) :
    adeleFullReducedEquiv K (monomial k f) = Reduced.monomial k f :=
  adeleFullReduced_monomial k f

example (k : Kˣ) (f : C₀(𝔸[K], ℂ)) (x : 𝔸[K]) (ξ : Orbit.Space Kˣ) (j : Kˣ) :
    Reduced.eval x (adeleFullReducedEquiv K (monomial k f)) ξ j =
      f (j • x) * ξ (k⁻¹ * j) :=
  fullReducedEquiv_monomial k f x ξ j

example [DecidableEq Kˣ] (a : adeleCrossedProduct K) (k : Kˣ) :
    Reduced.eval (0 : 𝔸[K]) (adeleFullReducedEquiv K a) (lp.single 2 k⁻¹ 1) 1 =
      fourier k a 0 := by
  change (Orbit.regular Kˣ (0 : 𝔸[K])).integrated a _ 1 = _
  rw [regular_entry, one_mul, inv_inv, one_smul, mul_one]

example (a b : adeleCrossedProduct K)
    (h : ∀ k, fourier k a = fourier k b) : a = b := adeleFourierExt h

example (a : adeleCrossedProduct ℚ) :
    fourier 1 (star a * a) = 0 ↔ a = 0 :=
  adeleFourierFaithful a

example (P : adeleCovariant K H) :
    ∃! ρ : adeleReducedCrossedProduct K →⋆ₙₐ[ℂ] (H →L[ℂ] H),
      ∀ k f, ρ (Reduced.monomial k f) = P.π f * P.op k :=
  adeleReducedIntegratedForm P

example (P : adeleCovariant K H) (a : adeleCrossedProduct K) :
    descend P.integrated (adeleFullReducedEquiv K a) = P.integrated a :=
  descend_reduction _ a

example : (descent Kˣ 𝔸[K]).IsEquivalence := inferInstance

example : Representation ℚˣ 𝔸[ℚ] ≌ ReducedRepresentation ℚˣ 𝔸[ℚ] :=
  adeleFullReducedRepresentationEquivalence ℚ

namespace ArithmeticTensor.FunctionAdeles

local notation "𝔽" => ZMod 2
local notation "L" => RatFunc 𝔽

example : Covariant Lˣ (AdeleRing 𝔽 L) ≌ Representation Lˣ (AdeleRing 𝔽 L) :=
  adeleRepresentationEquivalence 𝔽 L

example (P : adeleCovariant 𝔽 L H) (k : Lˣ) (f : C₀(AdeleRing 𝔽 L, ℂ)) :
    P.op k * P.π f * P.op k⁻¹ = P.π (translate k f) :=
  adeleCovariance P k f

example : Nondegenerate (Orbit.regular Lˣ (0 : AdeleRing 𝔽 L)).π :=
  adeleOrbit_nondegenerate 𝔽 L 0

example : ∃ a b : adeleCrossedProduct 𝔽 L, a * b ≠ b * a :=
  adeleCrossedProduct_noncommutative 𝔽 L

example : adeleCrossedProduct 𝔽 L ≃⋆ₐ[ℂ] adeleReducedCrossedProduct 𝔽 L :=
  adeleFullReducedEquiv 𝔽 L

example : Isometry (adeleFullReducedEquiv 𝔽 L) := adeleFullReduced_isometry 𝔽 L

example (a : adeleCrossedProduct 𝔽 L) :
    ‖a‖ = ⨆ x : AdeleRing 𝔽 L, ‖(Orbit.regular Lˣ x).integrated a‖ :=
  adeleRegularNorm a

example (a : adeleCrossedProduct 𝔽 L) :
    fourier 1 (star a * a) = 0 ↔ a = 0 :=
  adeleFourierFaithful a

example (P : adeleCovariant 𝔽 L H) :
    ∃! ρ : adeleReducedCrossedProduct 𝔽 L →⋆ₙₐ[ℂ] (H →L[ℂ] H),
      ∀ k f, ρ (Reduced.monomial k f) = P.π f * P.op k :=
  adeleReducedIntegratedForm P

example : Covariant Lˣ (AdeleRing 𝔽 L) ≌ ReducedRepresentation Lˣ (AdeleRing 𝔽 L) :=
  adeleReducedRepresentationEquivalence 𝔽 L

end ArithmeticTensor.FunctionAdeles

end AnalyticTests

noncomputable section DescentTests

open CategoryTheory ESheaf
open scoped TensorProduct

section NumberFields

open NumberField
open scoped NumberField.AdeleRing

variable {K : Type} [Field K] [NumberField K] (E : AdeleSheaf K)

-- The empty product has the scalar transport even with no labels at all.
example (t : unit (adeleScalars K) ⟶ unit (adeleScalars K)) (k : Kˣ) (a : 𝔸[K]) :
    marked t (k • a) = (unit (adeleScalars K)).transport k rfl (marked t a) :=
  ESheaf.Word.marked_diagonal (fun _ : Empty => unit (adeleScalars K)) .empty t k a

-- Both copies use the same multiplier, with no rank hypothesis on the stalks.
example (s : ∀ a, (tensor E E).M a) :
    (∃! t : unit (adeleScalars K) ⟶ tensor E E, ∀ a, underlying t a = s a) ↔
      (tensor E E).SectionOn Set.univ s ∧
        ∀ (k : Kˣ) (a : 𝔸[K]),
          s (k • a) = TensorProduct.map (E.tr k rfl) (E.tr k rfl) (s a) :=
  adeleTensorDescends_iff (fun _ : Unit => E) (.prod (.factor ()) (.factor ())) s

variable (hE : finiteLocallyFree _ E)

example (v : ∀ a, E.fiber a) :
    (∃! t : unit (adeleScalars K) ⟶ E, ∀ a, marked t a = v a) ↔
      E.ContinuousInFrames v ∧
        ∀ (k : Kˣ) (a : 𝔸[K]), v (k • a) = E.transport k rfl (v a) :=
  adeleEvaluatedDescends_iff (fun _ : Unit => E) (fun _ => hE) (.factor ()) v

example (k : Kˣ) (a : 𝔸[K]) (l : (dual hE).fiber a) :
    dualFiberEquiv hE (k • a) ((dual hE).transport k rfl l) =
      (dualFiberEquiv hE a l).comp (E.transport k⁻¹ (inv_smul_smul k a)) :=
  dualFiber_inverse_transpose hE k rfl (inv_smul_smul k a) l

-- The identity on E gives a quotient tensor whose contraction is the identity.
example : ∃ t : unit (adeleScalars K) ⟶ tensor (dual hE) E,
    ∀ a, Mixed.contract hE E a (underlying t a) = LinearMap.id := by
  obtain ⟨t, ht⟩ := (Mixed.tensorHomEquiv hE E).surjective (𝟙 E)
  exact ⟨t, fun a => congrArg (fun f => f.app a) ht⟩

-- Every evaluated endomorphism is represented by a continuous mixed tensor.
example (f : E ⟶ E) : (tensor (dual hE) E).ContinuousInFrames
    (fun a => (Mixed.fiberEquiv hE E a).symm (fiberMap f a)) := by
  obtain ⟨t, ht⟩ := (Mixed.tensorHomEquiv hE E).surjective f
  change Mixed.toMap hE E t = f at ht
  have he (a : 𝔸[K]) : (Mixed.fiberEquiv hE E a).symm (fiberMap f a) = marked t a := by
    apply (Mixed.fiberEquiv hE E a).symm_apply_eq.mpr
    rw [← ht]
    exact (Mixed.fiberContract_marked hE E t a).symm
  simp_rw [he]
  exact (fiberSection_iff_continuous (finiteLocallyFree_tensor (finiteLocallyFree_dual hE) hE)
    _).mp (marked_section t)

example (v : Place K) :
    ∃! t : unit (adeleScalars K) ⟶ v.line, ∀ a, v.coordinate a (marked t a) = v.value a :=
  (CharacterLine.descends_iff v.character (X := 𝔸[K]) v.value).mpr
    ⟨v.continuous_value, v.equivariant⟩

example (v : Place ℚ) :
    ¬ ∃ t : unit (adeleScalars ℚ) ⟶ v.line, ∀ a, v.coordinate a (marked t a) = 1 :=
  v.one_not_descended

-- The zero indicator on the trivial character line passes the arrow test
-- but fails the continuity test.
example (k : Kˣ) (a : 𝔸[K]) : originIndicator (k • a) = originIndicator a :=
  originIndicator_invariant k a

example : ¬ ∃ t : unit (adeleScalars ℚ) ⟶ CharacterLine.line (1 : ℚˣ →* TropicalRealˣ) 𝔸[ℚ],
    ∀ a, CharacterLine.coordinate 1 a (marked t a) = originIndicator a :=
  adele_originIndicator_not_descended ℚ

end NumberFields

namespace ArithmeticTensor.FunctionAdeles

local notation "𝔽" => ZMod 2
local notation "L" => RatFunc 𝔽

example (E : AdeleSheaf 𝔽 L) (hE : finiteLocallyFree _ E) (v : ∀ a, E.fiber a) :
    (∃! t : unit (adeleScalars 𝔽 L) ⟶ E, ∀ a, marked t a = v a) ↔
      E.ContinuousInFrames v ∧ ∀ a b (η : TensorIso (adeleScalars 𝔽 L) a b),
        v b = component η.val.hom E (v a) :=
  adeleTensorIsoDescends_iff hE v

example (v : Place L) :
    ∃! t : unit (adeleScalars 𝔽 L) ⟶ v.line 𝔽,
      ∀ a, v.coordinate 𝔽 a (marked t a) = v.value 𝔽 a :=
  (CharacterLine.descends_iff (v.character 𝔽) (X := AdeleRing 𝔽 L) (v.value 𝔽)).mpr
    ⟨v.continuous_value 𝔽, v.equivariant 𝔽⟩

example (v : Place L) :
    ¬ ∃ t : unit (adeleScalars 𝔽 L) ⟶ v.line 𝔽, ∀ a, v.coordinate 𝔽 a (marked t a) = 1 :=
  v.one_not_descended (F := 𝔽)

example : ¬ ∃ t : unit (adeleScalars 𝔽 L) ⟶
    CharacterLine.line (1 : Lˣ →* TropicalRealˣ) (AdeleRing 𝔽 L),
    ∀ a, CharacterLine.coordinate 1 a (marked t a) = originIndicator a :=
  adele_originIndicator_not_descended 𝔽 L

end ArithmeticTensor.FunctionAdeles

end DescentTests

-- Fail the test if a checked proof acquires an extra axiom, including a placeholder.
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``isGroupLikeElem_iff_existsUnique, ``basisEquivGroupLike,
      ``tropical_groupLike_iff, ``tropical_diagonal_counit_iff, ``relabelEquiv,
      ``labelEquiv_basis, ``commutesWithRight_iff, ``translatedFiberEquiv,
      ``regularTransportEquiv, ``regularTransportEquiv_id, ``regularTransportEquiv_comp,
      ``adeleTransportEquiv, ``adele_stabilizer_zero, ``adele_stabilizer_of_ne_zero,
      ``ideleEquivalence, ``principalIdeleIso, ``ideleAction_ker, ``ideleClassAction_injective,
      ``ideleFunctor_iso_iff, ``ESheaf.glue, ``ESheaf.omega, ``ESheaf.shiftIso,
      ``ESheaf.Free.fiberEquiv, ``ESheaf.Free.fromSection, ``ESheaf.Free.inclusion_basis,
      ``ESheaf.unitEquiv, ``ESheaf.shift_isTensor, ``ESheaf.Unital.on_germ,
      ``ESheaf.isTensor_iff_unital, ``ESheaf.reconstruction, ``ESheaf.reconstructionEquivalence,
      ``ContinuousScalars.sections_iff, ``tropicalContinuousMul, ``adeleReconstruction,
      ``adeleReconstruction_apply, ``adeleFiberGroupoidEquivalence, ``adeleAutZero,
      ``adeleAutSubsingleton, ``ESheaf.Tensor.Good.agree, ``ESheaf.Pairing.lift_unique,
      ``ESheaf.tensorComparison, ``ESheaf.isTensor_iff_square, ``ESheaf.omegaCore,
      ``ESheaf.isTensor_iff_isMonoidal, ``adeleMonoidalReconstruction,
      ``basis_of_aug, ``Topos.Point.omega, ``Topos.Point.evaluate_transpose, ``Topos.Point.probe_eq,
      ``Topos.Point.recoverIso, ``Topos.Point.recover_char, ``Topos.Point.shift_reconstruct,
      ``Topos.Point.reconstruct_shift, ``Topos.Point.isTensor_iff_unital, ``Topos.Point.reconstruction,
      ``Topos.Point.reconstruction_germ, ``Topos.Point.reconstruction_symm_germ,
      ``Topos.Pairing.Universal.comparison, ``Topos.Point.isTensor_iff_square,
      ``Topos.Point.squareReconstruction, ``Topos.Point.omegaCore, ``Topos.Point.isTensor_iff_isMonoidal,
      ``Topos.Point.monoidalReconstruction, ``Topos.Point.reconstructionEquivalence,
      ``Topos.siteReconstruction, ``Topos.tropicalReconstruction, ``Topos.tropicalSiteReconstruction,
      ``SetExample.iso_iff, ``RankOne.dichotomy, ``RankOne.exists_scale, ``RankOne.classification,
      ``RankOne.booleanScales, ``RankOne.inclusion_subsingleton,
      ``ArithmeticSite.flat_iff, ``ArithmeticSite.RankGroup.cone_flat,
      ``ArithmeticSite.RankGroup.Positive.common, ``ArithmeticSite.Flat.coord_injective,
      ``ArithmeticSite.Flat.positiveEquiv, ``ArithmeticSite.RankGroup.coneHomEquiv,
      ``ArithmeticSite.classification, ``ArithmeticSite.pointIsoEquiv,
      ``ArithmeticSite.inverseImagesFullyFaithful, ``ArithmeticSite.inverseImageIso,
      ``ArithmeticSite.Geometric.flat, ``ArithmeticSite.Geometric.comparison,
      ``ArithmeticSite.Geometric.exists_model, ``ArithmeticSite.Geometric.classification,
      ``ArithmeticSite.OrderedRankOne.rational_model, ``ArithmeticSite.OrderedRankOne.classification,
      ``ArithmeticSite.OrderedRankOne.siteClassification, ``ArithmeticSite.frobenius_mul,
      ``ArithmeticSite.scalars, ``ArithmeticSite.RankGroup.stalkEquiv,
      ``ArithmeticSite.RankGroup.inverseImageIso_scalars, ``ArithmeticSite.Valued.exists_model,
      ``ArithmeticSite.Valued.classification, ``ArithmeticSite.Valued.reconstruction,
      ``ArithmeticSite.Valued.reconstruction_germ, ``ArithmeticSite.Valued.fiberEquivalence,
      ``ArithmeticSite.Valued.tensorAut_cases, ``ArithmeticSite.Valued.booleanTensorAut,
      ``ArithmeticSite.Valued.inclusionTensorAut, ``ArithmeticSite.Prime.powers,
      ``ArithmeticSite.Prime.booleanAut, ``ArithmeticSite.Prime.booleanAut_scale,
      ``ArithmeticSite.Prime.inclusionAut,
      ``SiteGeometry.inverseImagesFullyFaithful, ``SiteGeometry.flat, ``SiteGeometry.cover_iso,
      ``SiteGeometry.comparison, ``SiteGeometry.equivalence,
      ``ScalingSite.topology, ``ScalingSite.total_flat, ``ScalingSite.push_injective,
      ``ScalingSite.lives_iff, ``ScalingSite.location_act, ``ScalingSite.location_natural,
      ``ScalingSite.Model.point, ``ScalingSite.Model.transform_surjective,
      ``ScalingSite.normalizedIso, ``ScalingSite.classification, ``ScalingSite.siteClassification,
      ``ScalingSite.Embedded.fiberEquiv_map, ``ScalingSite.Embedded.aut_subsingleton,
      ``ScalingSite.Zero.empty, ``ScalingSite.Zero.fiberEquiv_map, ``ScalingSite.Zero.siteMap_apply,
      ``ScalingSite.Zero.isoEquiv, ``ScalingSite.Zero.autEquiv,
      ``ScalingSite.Geometric.classification, ``ScalingSite.Geometric.cases,
      ``ScalingSite.Geometric.no_from_zero, ``ScalingSite.Geometric.no_to_zero,
      ``ScalingSite.Embedded.inverseImageHom_iff, ``ScalingSite.Embedded.inverseImageIso_iff,
      ``ScalingSite.Embedded.inverseImageAut, ``ScalingSite.Zero.inverseImageIso,
      ``ScalingSite.Zero.inverseImageHom_germ, ``ScalingSite.Zero.inverseImageAut,
      ``Topos.Scalars.map, ``ScalingSite.Chart.pull, ``ScalingSite.Chart.continuous,
      ``ScalingSite.isSheaf, ``ScalingSite.scalars, ``ScalingSite.Model.character,
      ``ScalingSite.Model.character_natural, ``ScalingSite.Model.existsUnique_character,
      ``ScalingSite.Model.character_not_injective, ``ScalingSite.Valued.classification,
      ``ScalingSite.Embedded.character_germ, ``ScalingSite.Zero.character_germ,
      ``ScalingSite.Model.reconstruction, ``ScalingSite.Embedded.tensorIso_iff,
      ``ScalingSite.Embedded.tensorAut, ``ScalingSite.Zero.tensorIso,
      ``ScalingSite.Zero.tensorAut, ``ScalingSite.no_mixed_tensorIso,
      ``ScalingSite.Model.germHom_apply, ``ScalingSite.Model.stage_cases₂,
      ``ScalingSite.Model.stage_eq_iff, ``ScalingSite.Model.Presentation.equiv,
      ``ScalingSite.Embedded.integral_chart, ``ScalingSite.Embedded.stalkEquiv,
      ``ScalingSite.Embedded.stalkEquiv_germ, ``ScalingSite.Embedded.stalkEquiv_affine,
      ``ScalingSite.Embedded.atOne_stalkEquiv, ``ScalingSite.Embedded.stalkEquiv_natural,
      ``ScalingSite.AtOne.ext_sides, ``ScalingSite.AtOne.corner_unique,
      ``ScalingSite.AtOne.corner_add_lt, ``ScalingSite.AtOne.corner_add_same,
      ``ScalingSite.AtOne.corner_mul, ``ScalingSite.SlopeData.normal_form,
      ``ScalingSite.Embedded.slopeEquiv, ``ScalingSite.Embedded.character_slopes,
      ``ScalingSite.LexScalar.outgoing_injective, ``ScalingSite.LexScalar.initial_finite_iff,
      ``ScalingSite.Zero.stalkEquiv, ``ScalingSite.Zero.stalkEquiv_line,
      ``ScalingSite.Zero.stalkEquiv_germ, ``ScalingSite.Zero.project_stalkEquiv,
      ``ScalingSite.Zero.stalkEquiv_natural, ``ScalingSite.Geometric.stalk_cases,
      ``ScalingSite.Valued.stalk_cases,
      ``FiniteFree.inverse_shape, ``FiniteFree.isUnit_iff_monomial,
      ``FiniteFree.System.base_change, ``FiniteFree.System.linearization,
      ``FiniteFree.System.linearIntertwiners, ``FiniteFree.arithmetic_action,
      ``FiniteFree.scaling_action, ``FiniteFree.scaling_cocycle,
      ``FiniteFree.Scaling.frames, ``FiniteFree.Scaling.Frame.recover,
      ``FiniteFree.Scaling.isSheaf, ``FiniteFree.Scaling.underlying, ``FiniteFree.Scaling.restrictLinear,
      ``FiniteFree.Scaling.linearMaps,
      ``FiniteFree.integral_primitive, ``FiniteFree.Split.gauge, ``FiniteFree.Split.gauge_red,
      ``FiniteFree.Split.constant_entries, ``FiniteFree.System.rational_unique,
      ``FiniteFree.Global.zero_of_eval, ``FiniteFree.Global.unit_affine, ``FiniteFree.Global.rigid,
      ``FiniteFree.arithmeticEquivalence, ``FiniteFree.arithmeticBraided,
      ``FiniteFree.scalingEquivalence, ``FiniteFree.scalingBraided, ``FiniteFree.permutation_action,
      ``FiniteFree.System.normalIso, ``FiniteFree.Weighted.same_weight, ``FiniteFree.Weighted.equivariant,
      ``FiniteFree.Weighted.Family.reconstruct, ``FiniteFree.Split.dual,
      ``FiniteFree.arithmeticDual, ``FiniteFree.scalingDual, ``FiniteFree.rank_one_exponent,
      ``FiniteFree.arithmeticLineIso, ``FiniteFree.characterLine_iso_iff, ``FiniteFree.logLine_iso_iff,
      ``FiniteFree.logLine_matrix, ``FiniteFree.rationalPoint_action,
      ``Place.continuous_value, ``Place.norm_principal, ``Place.value_log, ``Place.equivariant,
      ``Place.coord_punctured_other, ``CharacterLine.tensor, ``CharacterLine.coordinate_transport,
      ``GL.rescale, ``GL.translations, ``GL.fixing_of_unit, ``ESheaf.monoidalAutEquiv,
      ``ESheaf.comparison, ``ESheaf.comparisonOver, ``ESheaf.evaluateOver_tensor,
      ``ESheaf.Word.action_evaluate, ``ESheaf.Word.mem_prod, ``ESheaf.Word.comparison,
      ``ESheaf.jointComparison, ``ESheaf.mem_jointStabilizer, ``Place.tensor_zero_iff,
      ``Place.tensor_log, ``Place.transport, ``Place.fixes_iff, ``Place.translation_mem_iff,
      ``Place.stabilizer_of_ne_zero, ``Place.stabilizerEquiv, ``Place.tensor_value_over,
      ``Place.stabilizerOver_of_zero, ``Place.stabilizerOver_of_ne_zero, ``adeleIsotropy,
      ``Place.comparison_apply, ``Place.nonextendible, ``Place.punctured_example,
      ``Place.comparison_at_origin, ``Place.comparison_surjective_iff,
      ``RankOne.exists_ratio, ``RankOne.restriction_mono, ``RankOne.exists_weight,
      ``RankOne.weightMap_injective, ``ArithmeticSite.Valued.weighted_arrow_iff,
      ``RationalAdele.integral_iff, ``RationalAdele.exists_at, ``RationalAdele.subgroup_eq_iff,
      ``RationalAdele.local_global, ``RationalAdele.exists_finitePart, ``RationalAdele.finiteEquiv,
      ``RationalAdele.subgroup_eq_iff_unit, ``RationalAdele.integralIdele_injective,
      ``RationalAdele.doubleClass_eq, ``RationalAdele.criterion, ``RationalAdele.valued_restriction,
      ``RationalAdele.valued_surjective, ``RationalAdele.valued_iso_iff,
      ``RationalAdele.arithmeticEquiv, ``RationalAdele.arithmeticEquiv_apply,
      ``RationalAdele.arithmetic_iso_iff, ``RationalAdele.arithmetic_tensorIso_iff,
      ``ArithmeticSite.Valued.toScaling, ``RationalAdele.scalingEquiv,
      ``RationalAdele.scaling_iso_iff, ``RationalAdele.scaling_tensorIso_iff,
      ``RationalAdele.pointClasses_apply, ``RationalAdele.boolean_iff,
      ``RationalAdele.mem_integralIdele_range, ``RationalAdele.subgroup_zero,
      ``RationalAdele.mem_subgroup_one, ``RationalAdele.unit_character,
      ``RationalAdele.full_tensorIso_iff, ``RationalAdele.finite_sign_example,
      ``ESheaf.finiteLocallyFree_line, ``ESheaf.jointly_faithful, ``ESheaf.finiteFiber_jointly_faithful,
      ``UnitAction.action_ker, ``UnitAction.iso_iff,
      ``FunctionAdeles.Place.nonarchimedean, ``FunctionAdeles.pole_bound, ``FunctionAdeles.finite_poles,
      ``FunctionAdeles.extend_absoluteValue, ``FunctionAdeles.degreeAbs_equiv,
      ``FunctionAdeles.infinity_nonempty, ``FunctionAdeles.infinity_finite,
      ``FunctionAdeles.exists_finite_place, ``FunctionAdeles.Place.isOpen_integers,
      ``FunctionAdeles.AdeleRing.diagonal, ``FunctionAdeles.AdeleRing.algebraMap_injective,
      ``FunctionAdeles.AdeleRing.continuous_multiplier, ``FunctionAdeles.adeleTransportEquiv,
      ``FunctionAdeles.adeleReconstruction, ``FunctionAdeles.adeleReconstruction_apply,
      ``FunctionAdeles.adeleReconstruction_comp, ``FunctionAdeles.adeleFiberGroupoidEquivalence,
      ``FunctionAdeles.adeleMonoidalReconstruction, ``FunctionAdeles.adeleMonoidalReconstruction_apply,
      ``FunctionAdeles.existsUnique_multiplier, ``FunctionAdeles.adeleIsotropy,
      ``FunctionAdeles.adeleAutZeroMulEquiv, ``FunctionAdeles.monoidalAutZero,
      ``FunctionAdeles.tensorAut_eq_one, ``FunctionAdeles.finitePart_ne_zero,
      ``FunctionAdeles.finitePart_not_isUnit, ``FunctionAdeles.finitePart_aut,
      ``FunctionAdeles.finitePart_not_origin, ``FunctionAdeles.TensorArrow.presentation,
      ``FunctionAdeles.TensorArrow.source_etale, ``FunctionAdeles.TensorArrow.target_etale,
      ``FunctionAdeles.TensorArrow.continuous_identity, ``FunctionAdeles.TensorArrow.continuous_inverse,
      ``FunctionAdeles.TensorArrow.continuous_compose, ``FunctionAdeles.principalIdele_injective,
      ``FunctionAdeles.principalIdeleIso, ``FunctionAdeles.ideleEquivalence,
      ``FunctionAdeles.ideleAction_ker, ``FunctionAdeles.ideleClassAction_injective,
      ``FunctionAdeles.ideleFunctor_iso_iff, ``FunctionAdeles.Place.continuous_value,
      ``FunctionAdeles.Place.tensor_value, ``FunctionAdeles.Place.reconstruction_on_line,
      ``FunctionAdeles.adeleFiniteFiber_jointly_faithful, ``FunctionAdeles.not_faithful_origin,
      ``FunctionAdeles.Place.finite_not_faithful_of_zero,
      ``Crossed.translate_apply, ``Crossed.Pair.covariance, ``Crossed.fullCStar,
      ``Crossed.monomial_mul, ``Crossed.monomial_star, ``Crossed.universal_norm,
      ``Crossed.Pair.integrated_unique, ``Crossed.Pair.integrated_sum,
      ``Crossed.Total.extend_apply, ``Crossed.Rep.recover, ``Crossed.Rep.integrated_recover,
      ``Crossed.Pair.integrated_nondegenerate, ``Crossed.Pair.recover_integrated,
      ``Crossed.correspondence, ``Crossed.intertwines_iff, ``Crossed.representationEquivalence,
      ``Crossed.Orbit.term_apply, ``Crossed.matrix_entry, ``Crossed.polynomial_injective,
      ``Crossed.polynomial_dense, ``Crossed.polynomial_mul, ``Crossed.polynomial_star,
      ``Crossed.Pair.integrated_polynomial, ``Crossed.norm_polynomial_eq,
      ``Crossed.norm_polynomial_le, ``Crossed.fourier_polynomial, ``Crossed.fourier_contract,
      ``Crossed.norm_monomial, ``Crossed.coeff_injective, ``Crossed.Orbit.regular_nondegenerate,
      ``Crossed.noncommuting, ``compact_unit_ball, ``compact_adic_integers, ``adeleLocallyCompact,
      ``adelePullback, ``adeleCovariance, ``adeleIntegratedForm, ``adeleRepresentationEquivalence,
      ``adeleOrbit_nondegenerate, ``adeleCrossedProduct_noncommutative,
      ``FunctionAdeles.Place.compact_integers, ``FunctionAdeles.adeleLocallyCompact,
      ``FunctionAdeles.adelePullback, ``FunctionAdeles.adeleCovariance,
      ``FunctionAdeles.adeleIntegratedForm, ``FunctionAdeles.adeleRepresentationEquivalence,
      ``FunctionAdeles.adeleOrbit_nondegenerate, ``FunctionAdeles.adeleCrossedProduct_noncommutative,
      ``Crossed.reducedCStar, ``Crossed.regularTerm_apply, ``Crossed.reduction_monomial,
      ``Crossed.eval_reduction, ``Crossed.Reduced.norm_eq, ``Crossed.reduction_contract,
      ``Crossed.reduction_dense, ``Crossed.reduced_polynomial_dense,
      ``Crossed.card_products_le, ``Crossed.le_of_dyadic_bound, ``Crossed.Supported.mul,
      ``Crossed.Supported.adjoint, ``Crossed.Supported.dyadic_bound, ``Crossed.fourier_le_reduced,
      ``Crossed.norm_reduction_polynomial, ``Crossed.norm_reduction, ``Crossed.regular_norm,
      ``Crossed.regular_ext, ``Crossed.reduction_isometry, ``Crossed.reduction_bijective,
      ``Crossed.fullReducedEquiv, ``Crossed.fullReducedEquiv_monomial,
      ``Crossed.regular_entry, ``Crossed.reduction_eq_iff_fourier, ``Crossed.fourier_ext,
      ``Crossed.fourier_one_star_mul_self_eq_zero, ``Crossed.fourier_one_faithful,
      ``Crossed.descend_reduction, ``Crossed.descend_nondegenerate,
      ``Crossed.Pair.reduced_integrated_unique, ``Crossed.fullReducedRepresentationEquivalence,
      ``Crossed.reducedRepresentationEquivalence, ``adeleFullReducedEquiv,
      ``adeleFullReduced_isometry, ``adeleFullReduced_monomial, ``adeleRegularNorm,
      ``adeleFourierExt, ``adeleFourierFaithful, ``adeleReducedIntegratedForm,
      ``adeleFullReducedRepresentationEquivalence, ``adeleReducedRepresentationEquivalence,
      ``FunctionAdeles.adeleFullReducedEquiv, ``FunctionAdeles.adeleFullReduced_isometry,
      ``FunctionAdeles.adeleFullReduced_monomial, ``FunctionAdeles.adeleRegularNorm,
      ``FunctionAdeles.adeleFourierExt, ``FunctionAdeles.adeleFourierFaithful,
      ``FunctionAdeles.adeleReducedIntegratedForm,
      ``FunctionAdeles.adeleFullReducedRepresentationEquivalence,
      ``FunctionAdeles.adeleReducedRepresentationEquivalence,
      ``ESheaf.sectionEquiv, ``ESheaf.descends_iff, ``ESheaf.section_descends_iff,
      ``ESheaf.marked_fixed, ``ESheaf.section_ext_of_eventually, ``ESheaf.FiberSection.lift,
      ``ESheaf.evaluatedSectionEquiv, ``ESheaf.fiberSection_iff_continuous,
      ``ESheaf.continuous_descends_iff, ``ESheaf.finiteLocallyFree_tensor,
      ``ESheaf.finiteLocallyFree_dual, ``ESheaf.dual_transport, ``ESheaf.dualFiberEquiv,
      ``ESheaf.dualFiber_inverse_transpose, ``ESheaf.transport_tensor, ``ESheaf.Word.diagonal_eq,
      ``ESheaf.Word.fiberDiagonal_eq, ``ESheaf.Word.tensor_descends_iff,
      ``ESheaf.Word.marked_diagonal, ``ESheaf.Word.evaluated_descends_iff,
      ``ESheaf.Mixed.tensorHomEquiv, ``ESheaf.map_descends_iff, ``ESheaf.Word.mixed_descends_iff,
      ``ESheaf.Mixed.fiberEquiv, ``ESheaf.Mixed.fiberContract_marked,
      ``ESheaf.mixed_fiber_descends_iff, ``ESheaf.tensorIso_descends_iff,
      ``CharacterLine.descends_iff, ``CharacterLine.zero_of_fixed,
      ``adeleTensorDescends_iff, ``adeleEvaluatedDescends_iff, ``adeleTensorIsoDescends_iff,
      ``adeleMixedDescends_iff, ``Place.every_tensor_zero, ``Place.one_not_descended,
      ``FunctionAdeles.adeleTensorDescends_iff, ``FunctionAdeles.adeleEvaluatedDescends_iff,
      ``FunctionAdeles.adeleTensorIsoDescends_iff, ``FunctionAdeles.adeleMixedDescends_iff,
      ``FunctionAdeles.Place.every_tensor_zero, ``FunctionAdeles.Place.one_not_descended,
      ``originIndicator_invariant, ``originIndicator_descends_iff, ``adele_zero_not_isolated,
      ``adele_originIndicator_not_descended, ``FunctionAdeles.adele_zero_not_isolated,
      ``FunctionAdeles.adele_originIndicator_not_descended] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"

#print axioms ArithmeticTensor.isGroupLikeElem_iff_existsUnique
#print axioms ArithmeticTensor.tropical_diagonal_counit_iff
#print axioms ArithmeticTensor.adeleTransportEquiv
#print axioms ArithmeticTensor.ideleFunctor_iso_iff
#print axioms ArithmeticTensor.ESheaf.reconstructionEquivalence
#print axioms ArithmeticTensor.adeleFiberGroupoidEquivalence
#print axioms ArithmeticTensor.adeleMonoidalReconstruction
#print axioms ArithmeticTensor.Topos.tropicalSiteReconstruction
#print axioms ArithmeticTensor.Topos.Point.reconstructionEquivalence
#print axioms ArithmeticTensor.Topos.Point.monoidalReconstruction
#print axioms SetExample.iso_iff
#print axioms ArithmeticTensor.RankOne.classification
#print axioms ArithmeticTensor.ArithmeticSite.OrderedRankOne.classification
#print axioms ArithmeticTensor.ArithmeticSite.OrderedRankOne.siteClassification
#print axioms ArithmeticTensor.ArithmeticSite.RankGroup.stalkEquiv
#print axioms ArithmeticTensor.ArithmeticSite.Valued.fiberEquivalence
#print axioms ArithmeticTensor.ArithmeticSite.Valued.tensorAut_cases
#print axioms ArithmeticTensor.ArithmeticSite.Prime.booleanAut_scale
#print axioms ArithmeticTensor.SiteGeometry.equivalence
#print axioms ArithmeticTensor.ScalingSite.siteClassification
#print axioms ArithmeticTensor.ScalingSite.Geometric.classification
#print axioms ArithmeticTensor.ScalingSite.Embedded.inverseImageAut
#print axioms ArithmeticTensor.ScalingSite.Zero.inverseImageAut
#print axioms ArithmeticTensor.ScalingSite.isSheaf
#print axioms ArithmeticTensor.ScalingSite.Valued.classification
#print axioms ArithmeticTensor.ScalingSite.Model.character_not_injective
#print axioms ArithmeticTensor.ScalingSite.Embedded.tensorAut
#print axioms ArithmeticTensor.ScalingSite.Zero.tensorAut
#print axioms ArithmeticTensor.ScalingSite.Embedded.stalkEquiv
#print axioms ArithmeticTensor.ScalingSite.Embedded.slopeEquiv
#print axioms ArithmeticTensor.ScalingSite.Zero.stalkEquiv
#print axioms ArithmeticTensor.ScalingSite.Geometric.stalk_cases
#print axioms ArithmeticTensor.ScalingSite.Valued.stalk_cases
#print axioms ArithmeticTensor.FiniteFree.isUnit_iff_monomial
#print axioms ArithmeticTensor.FiniteFree.arithmeticEquivalence
#print axioms ArithmeticTensor.FiniteFree.scalingEquivalence
#print axioms ArithmeticTensor.FiniteFree.arithmeticDual
#print axioms ArithmeticTensor.FiniteFree.scalingDual
#print axioms ArithmeticTensor.Place.tensor_value
#print axioms ArithmeticTensor.Place.translation_mem_iff
#print axioms ArithmeticTensor.Place.punctured_example
#print axioms ArithmeticTensor.Place.nonextendible
#print axioms ArithmeticTensor.Place.comparison_surjective_iff
#print axioms ArithmeticTensor.ESheaf.jointComparison
#print axioms ArithmeticTensor.RationalAdele.finiteEquiv
#print axioms ArithmeticTensor.RationalAdele.arithmeticEquiv
#print axioms ArithmeticTensor.RationalAdele.scalingEquiv
#print axioms ArithmeticTensor.RationalAdele.pointClasses_apply
#print axioms ArithmeticTensor.RationalAdele.finite_sign_example
#print axioms ArithmeticTensor.FunctionAdeles.finite_poles
#print axioms ArithmeticTensor.FunctionAdeles.infinity_nonempty
#print axioms ArithmeticTensor.FunctionAdeles.adeleMonoidalReconstruction
#print axioms ArithmeticTensor.FunctionAdeles.existsUnique_multiplier
#print axioms ArithmeticTensor.FunctionAdeles.adeleFiberGroupoidEquivalence
#print axioms ArithmeticTensor.FunctionAdeles.monoidalAutZero
#print axioms ArithmeticTensor.FunctionAdeles.TensorArrow.continuous_compose
#print axioms ArithmeticTensor.FunctionAdeles.ideleFunctor_iso_iff
#print axioms ArithmeticTensor.FunctionAdeles.adeleFiniteFiber_jointly_faithful
#print axioms ArithmeticTensor.FunctionAdeles.Place.reconstruction_on_line
#print axioms ArithmeticTensor.Crossed.universal_norm
#print axioms ArithmeticTensor.Crossed.polynomial_injective
#print axioms ArithmeticTensor.adeleIntegratedForm
#print axioms ArithmeticTensor.adeleRepresentationEquivalence
#print axioms ArithmeticTensor.adeleCrossedProduct_noncommutative
#print axioms ArithmeticTensor.FunctionAdeles.adeleRepresentationEquivalence
#print axioms ArithmeticTensor.FunctionAdeles.adeleCrossedProduct_noncommutative
#print axioms ArithmeticTensor.Crossed.norm_reduction
#print axioms ArithmeticTensor.Crossed.fullReducedEquiv
#print axioms ArithmeticTensor.Crossed.fourier_one_faithful
#print axioms ArithmeticTensor.adeleFullReducedEquiv
#print axioms ArithmeticTensor.adeleReducedRepresentationEquivalence
#print axioms ArithmeticTensor.FunctionAdeles.adeleFullReducedEquiv
#print axioms ArithmeticTensor.FunctionAdeles.adeleReducedRepresentationEquivalence
#print axioms ArithmeticTensor.adeleTensorDescends_iff
#print axioms ArithmeticTensor.adeleEvaluatedDescends_iff
#print axioms ArithmeticTensor.adeleMixedDescends_iff
#print axioms ArithmeticTensor.ESheaf.dualFiber_inverse_transpose
#print axioms ArithmeticTensor.ESheaf.mixed_fiber_descends_iff
#print axioms ArithmeticTensor.FunctionAdeles.adeleTensorIsoDescends_iff
#print axioms ArithmeticTensor.FunctionAdeles.adeleEvaluatedDescends_iff
#print axioms ArithmeticTensor.FunctionAdeles.Place.one_not_descended
#print axioms ArithmeticTensor.adele_originIndicator_not_descended
#print axioms ArithmeticTensor.FunctionAdeles.adele_originIndicator_not_descended
