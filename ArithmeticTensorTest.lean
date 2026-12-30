module

import ArithmeticTensor
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! # Regression checks for the free tropical coalgebra -/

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
      ``adeleAutSubsingleton] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"

#print axioms ArithmeticTensor.isGroupLikeElem_iff_existsUnique
#print axioms ArithmeticTensor.tropical_diagonal_counit_iff
#print axioms ArithmeticTensor.adeleTransportEquiv
#print axioms ArithmeticTensor.ideleFunctor_iso_iff
#print axioms ArithmeticTensor.ESheaf.reconstructionEquivalence
#print axioms ArithmeticTensor.adeleFiberGroupoidEquivalence
