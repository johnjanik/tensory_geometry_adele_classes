module

public import ArithmeticTensor.SectionDescent
public import ArithmeticTensor.LocallyFree

/-!
# Recognizing descent after evaluation

For continuous scalar germs and a finite locally free target, local
representatives of a fiber section agree on overlaps as germs. This
recovers the underlying section before checking its equivariance.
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
  {H : ESheaf (ContinuousScalars.base R G X)}

/-- The local lift condition suffices. No choices of compatible lifts
on intersections are required. -/
theorem FiberSection.lift {v : ∀ x, H.fiber x} (hv : H.FiberSection v)
    (hH : finiteLocallyFree _ H) :
    ∃! s : ∀ x, H.M x, (∀ x, H.charts.good s x) ∧ ∀ x, H.germ x (s x) = v x := by
  choose r hr he using hv
  let s (x : X) := r x x
  have hs (x) : H.charts.good s x := by
    apply H.charts.congr (hr x)
    filter_upwards [H.charts.nearby (hr x), eventually_eventually_nhds.mpr (he x)] with y hy h
    exact section_ext_of_eventually (s := r x) (t := r y) hH hy (hr y)
      ((h.and (he y)).mono fun _ e => e.1.trans e.2.symm)
  have val (x) : H.germ x (s x) = v x := (he x).self_of_nhds
  refine ⟨s, ⟨hs, val⟩, ?_⟩
  rintro t ⟨ht, h⟩
  exact funext fun x => section_ext_of_eventually hH (ht x) (hs x)
    (Eventually.of_forall fun y => (h y).trans (val y).symm)

/-- Test a genuine section for equivariance on its values alone. -/
theorem invariant_iff_fiber (hH : finiteLocallyFree _ H) {s : ∀ x, H.M x}
    (hs : ∀ x, H.charts.good s x) :
    H.Invariant s ↔ H.FiberInvariant (fun x => H.germ x (s x)) := by
  constructor
  · intro he g x
    simp only [transport_germ, he g x]
  · intro he g x
    have aux (y : X) : s y = H.tr g (smul_inv_smul g y) (s (g⁻¹ • y)) := by
      apply section_ext_of_eventually hH (hs y) (H.tr_good g (hs _))
      apply Eventually.of_forall
      intro z
      have h (w t : X) (p : g • w = t) : H.germ t (s t) = H.transport g p (H.germ w (s w)) := by
        subst t
        exact he g w
      rw [← transport_germ]
      exact h _ _ _
    have h (z : X) (p : g • x = z) : s z = H.tr g p (s x) := by
      have hx : g⁻¹ • z = x := by rw [← p, inv_smul_smul]
      subst x
      exact aux z
    exact h _ rfl

theorem marked_ext (hH : finiteLocallyFree _ H) {t u : unit _ ⟶ H}
    (h : ∀ x, marked t x = marked u x) : t = u := by
  apply unit_hom_ext
  intro x
  apply section_ext_of_eventually hH (underlying_good t x) (underlying_good u x)
  exact Eventually.of_forall fun y =>
    (underlying_marked t y).symm.trans ((h y).trans (underlying_marked u y))

/-- A fiberwise tensor comes from a unique quotient tensor iff it is
locally a section and transforms along every arrow. -/
theorem fiber_descends_iff (hH : finiteLocallyFree _ H) (v : ∀ x, H.fiber x) :
    (∃! t : unit _ ⟶ H, ∀ x, marked t x = v x) ↔ H.FiberSection v ∧ H.FiberInvariant v := by
  constructor
  · rintro ⟨t, ht, _⟩
    rw [← funext ht]
    exact ⟨marked_section t, marked_invariant t⟩
  · rintro ⟨hv, he⟩
    obtain ⟨s, ⟨hs, hv'⟩, _⟩ := hv.lift hH
    have hi := (invariant_iff_fiber hH hs).mpr (by rw [funext hv']; exact he)
    let t := ofInvariant s hs hi
    have ht (x) : marked t x = v x := by
      rw [underlying_marked, show underlying t x = s x from underlying_ofInvariant s hs hi x, hv']
    exact ⟨t, ht, fun u hu => marked_ext hH fun x => (hu x).trans (ht x).symm⟩

def evaluatedSectionEquiv (hH : finiteLocallyFree _ H) :
    (unit _ ⟶ H) ≃ {v : ∀ x, H.fiber x // H.FiberSection v ∧ H.FiberInvariant v} :=
  Equiv.ofBijective (fun t => ⟨marked t, marked_section t, marked_invariant t⟩)
    ⟨fun _ _ h => marked_ext hH (congrFun (congrArg Subtype.val h)), fun v => by
      obtain ⟨t, ht, _⟩ := (fiber_descends_iff hH v.val).mpr v.property
      exact ⟨t, Subtype.ext (funext ht)⟩⟩

end ArithmeticTensor.ESheaf
