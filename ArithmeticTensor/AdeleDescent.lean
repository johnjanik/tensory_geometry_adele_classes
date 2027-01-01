module

public import ArithmeticTensor.MixedFiber
public import ArithmeticTensor.OriginDescent

/-!
# Which tensors descend to the adèle quotient? (page 2)

The quotient is the full transformation groupoid. Every adèle is
included, and every multiplier must be tested at the fixed origin.
-/

@[expose] public section

open Filter Topology CategoryTheory
open scoped TensorProduct
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}
  {E F : ESheaf B} {x y : X}

variable [ContinuousConstSMul G X] [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]

theorem tensorIso_descends_iff {H : ESheaf (ContinuousScalars.base R G X)}
    (hH : finiteLocallyFree _ H) (v : ∀ x, H.fiber x) :
    (∃! t : unit _ ⟶ H, ∀ x, marked t x = v x) ↔
      H.ContinuousInFrames v ∧ ∀ x y (η : TensorIso (ContinuousScalars.base R G X) x y),
        v y = component η.val.hom H (v x) := by
  constructor
  · rintro ⟨t, ht, hu⟩
    refine ⟨((continuous_descends_iff hH v).mp ⟨t, ht, hu⟩).1, ?_⟩
    intro x y η
    rw [← ht, ← ht, marked, marked, natural, η.property.unit]
  · rintro ⟨hc, he⟩
    exact (continuous_descends_iff hH v).mpr
      ⟨hc, fun g x => he x (g • x) ⟨shiftIso _ g rfl, shift_isTensor _ g rfl⟩⟩

end ArithmeticTensor.ESheaf

namespace ArithmeticTensor

open ESheaf

section NumberFields

open NumberField
open scoped NumberField.AdeleRing

variable {K : Type u} [Field K] [NumberField K]

variable {I : Type*}

/-- The stalk criterion on arbitrary sheaves, with the given tensor bracketing. -/
theorem adeleTensorDescends_iff (D : I → AdeleSheaf K) (w : Word I)
    (s : ∀ a, (w.obj D).M a) :
    (∃! t : unit (adeleScalars K) ⟶ w.obj D, ∀ a, underlying t a = s a) ↔
      (w.obj D).SectionOn Set.univ s ∧
        ∀ (k : Kˣ) (a : 𝔸[K]), s (k • a) = w.diagonal D k rfl (s a) :=
  w.tensor_descends_iff D s

/-- For finite locally free factors the ordinary fiberwise formula suffices
together with continuity in local frames. -/
theorem adeleEvaluatedDescends_iff (D : I → AdeleSheaf K)
    (hD : ∀ i, finiteLocallyFree _ (D i)) (w : Word I) (v : ∀ a, (w.obj D).fiber a) :
    (∃! t : unit (adeleScalars K) ⟶ w.obj D, ∀ a, marked t a = v a) ↔
      (w.obj D).ContinuousInFrames v ∧
        ∀ (k : Kˣ) (a : 𝔸[K]), v (k • a) = w.fiberDiagonal D k rfl (v a) := by
  rw [w.evaluated_descends_iff D hD, fiberSection_iff_continuous (w.finite_obj D hD)]

/-- Equivalently, one can test transport by every tensor isomorphism
of the full evaluated fiber functors. -/
theorem adeleTensorIsoDescends_iff {E : AdeleSheaf K} (hE : finiteLocallyFree _ E)
    (v : ∀ a, E.fiber a) :
    (∃! t : unit (adeleScalars K) ⟶ E, ∀ a, marked t a = v a) ↔
      E.ContinuousInFrames v ∧ ∀ a b (η : TensorIso (adeleScalars K) a b),
        v b = component η.val.hom E (v a) :=
  tensorIso_descends_iff hE v

/-- Maps between mixed powers are represented by quotient tensors
precisely when they preserve local sections and intertwine both actions. -/
theorem adeleMixedDescends_iff (D : I → AdeleSheaf K) (p q : Word I)
    (hp : finiteLocallyFree _ (p.obj D))
    (f : ∀ a, (p.obj D).M a →ₗ[(adeleScalars K).O a] (q.obj D).M a) :
    (∃! t : unit (adeleScalars K) ⟶ tensor (dual hp) (q.obj D),
      ∀ a, Mixed.contract hp (q.obj D) a (underlying t a) = f a) ↔
      (∀ s a, (p.obj D).charts.good s a →
        (q.obj D).charts.good (fun b => f b (s b)) a) ∧
      ∀ (k : Kˣ) (a : 𝔸[K]) (m : (p.obj D).M a),
        f (k • a) (p.diagonal D k rfl m) = q.diagonal D k rfl (f a m) :=
  Word.mixed_descends_iff D p q hp f

/-- The continuous constant section 1 of the underlying place line fails
the stabilizer test at the origin. -/
theorem Place.one_not_descended (v : Place K) :
    ¬ ∃ t : unit (adeleScalars K) ⟶ v.line,
      ∀ a, v.coordinate a (marked t a) = 1 := by
  rintro ⟨t, ht⟩
  have h := ht 0
  rw [v.every_tensor_zero, map_zero] at h
  exact zero_ne_one h

end NumberFields

namespace FunctionAdeles

variable {F : Type*} {K : Type u} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

variable {I : Type*}

/-- The stalk criterion on arbitrary sheaves, with the given tensor bracketing. -/
theorem adeleTensorDescends_iff (D : I → AdeleSheaf F K) (w : Word I)
    (s : ∀ a, (w.obj D).M a) :
    (∃! t : unit (adeleScalars F K) ⟶ w.obj D, ∀ a, underlying t a = s a) ↔
      (w.obj D).SectionOn Set.univ s ∧
        ∀ (k : Kˣ) (a : AdeleRing F K), s (k • a) = w.diagonal D k rfl (s a) :=
  w.tensor_descends_iff D s

/-- For finite locally free factors the ordinary fiberwise formula suffices
together with continuity in local frames. -/
theorem adeleEvaluatedDescends_iff (D : I → AdeleSheaf F K)
    (hD : ∀ i, finiteLocallyFree _ (D i)) (w : Word I) (v : ∀ a, (w.obj D).fiber a) :
    (∃! t : unit (adeleScalars F K) ⟶ w.obj D, ∀ a, marked t a = v a) ↔
      (w.obj D).ContinuousInFrames v ∧
        ∀ (k : Kˣ) (a : AdeleRing F K), v (k • a) = w.fiberDiagonal D k rfl (v a) := by
  rw [w.evaluated_descends_iff D hD, fiberSection_iff_continuous (w.finite_obj D hD)]

/-- Equivalently, one can test transport by every tensor isomorphism
of the full evaluated fiber functors. -/
theorem adeleTensorIsoDescends_iff {E : AdeleSheaf F K} (hE : finiteLocallyFree _ E)
    (v : ∀ a, E.fiber a) :
    (∃! t : unit (adeleScalars F K) ⟶ E, ∀ a, marked t a = v a) ↔
      E.ContinuousInFrames v ∧ ∀ a b (η : TensorIso (adeleScalars F K) a b),
        v b = component η.val.hom E (v a) :=
  tensorIso_descends_iff hE v

/-- Maps between mixed powers are represented by quotient tensors
precisely when they preserve local sections and intertwine both actions. -/
theorem adeleMixedDescends_iff (D : I → AdeleSheaf F K) (p q : Word I)
    (hp : finiteLocallyFree _ (p.obj D))
    (f : ∀ a, (p.obj D).M a →ₗ[(adeleScalars F K).O a] (q.obj D).M a) :
    (∃! t : unit (adeleScalars F K) ⟶ tensor (dual hp) (q.obj D),
      ∀ a, Mixed.contract hp (q.obj D) a (underlying t a) = f a) ↔
      (∀ s a, (p.obj D).charts.good s a →
        (q.obj D).charts.good (fun b => f b (s b)) a) ∧
      ∀ (k : Kˣ) (a : AdeleRing F K) (m : (p.obj D).M a),
        f (k • a) (p.diagonal D k rfl m) = q.diagonal D k rfl (f a m) :=
  Word.mixed_descends_iff D p q hp f

/-- The continuous constant section 1 of the underlying place line fails
the stabilizer test at the origin. -/
theorem Place.one_not_descended (v : Place K) :
    ¬ ∃ t : unit (adeleScalars F K) ⟶ v.line F,
      ∀ a, v.coordinate F a (marked t a) = 1 := by
  rintro ⟨t, ht⟩
  have h := ht 0
  rw [v.every_tensor_zero F, map_zero] at h
  exact zero_ne_one h

end FunctionAdeles
end ArithmeticTensor
