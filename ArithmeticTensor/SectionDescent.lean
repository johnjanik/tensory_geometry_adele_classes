module

public import ArithmeticTensor.MarkedTensor

/-!
# Sections on a transformation groupoid

Evaluation at the unit section identifies morphisms out of the tensor unit
with equivariant global sections on X. This calculation uses stalks and
works for all equivariant sheaves, including those of infinite rank.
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

/-- Evaluate a quotient tensor on the germ of 1 at every point. -/
def underlying (t : unit B ⟶ E) (x : X) : E.M x := t.app x 1

theorem underlying_good (t : unit B ⟶ E) (x : X) : E.charts.good (underlying t) x :=
  t.good (B.one x)

theorem underlying_equiv (t : unit B ⟶ E) (g : G) (p : g • x = y) :
    underlying t y = E.tr g p (underlying t x) := by
  have h := t.equiv g p 1
  change t.app y (B.tr g p 1) = _ at h
  rw [map_one] at h
  exact h

theorem underlying_marked (t : unit B ⟶ E) (x : X) :
    marked t x = E.germ x (underlying t x) :=
  fiberMap_germ _ _

theorem unit_hom_apply (t : unit B ⟶ E) (x : X) (a : B.O x) :
    t.app x a = a • underlying t x := by
  change t.app x a = a • t.app x 1
  rw [← map_smul]
  exact congrArg (t.app x) (mul_one a).symm

theorem unit_hom_ext {t v : unit B ⟶ E} (h : ∀ x, underlying t x = underlying v x) :
    t = v := by
  apply Hom.ext
  funext x
  apply LinearMap.ext
  intro a
  rw [unit_hom_apply, unit_hom_apply, h]

/-- Equivariance for all multiplication arrows, including stabilizers. -/
def Invariant (E : ESheaf B) (s : ∀ x, E.M x) : Prop :=
  ∀ (g : G) (x : X), s (g • x) = E.tr g rfl (s x)

theorem Invariant.along {s : ∀ x, E.M x} (h : E.Invariant s) (g : G) (p : g • x = y) :
    s y = E.tr g p (s x) := by
  subst y
  exact h g x

/-- Multiplication by the section is linear over the scalar germs. -/
def ofInvariant (s : ∀ x, E.M x) (hs : ∀ x, E.charts.good s x) (he : E.Invariant s) :
    unit B ⟶ E where
  app x := LinearMap.toSpanSingleton (B.O x) (E.M x) (s x)
  good {c x} hc := E.scale hc (hs x)
  equiv g {x y} p a := by
    change B.tr g p a • s y = E.tr g p (a • s x)
    rw [map_smulₛₗ, he.along g p]

@[simp] theorem underlying_ofInvariant (s : ∀ x, E.M x) (hs : ∀ x, E.charts.good s x)
    (he : E.Invariant s) (x : X) : underlying (ofInvariant s hs he) x = s x :=
  one_smul (B.O x) (s x)

/-- Page 2, as a bijection with the invariant sections of the underlying sheaf. -/
def sectionEquiv (E : ESheaf B) :
    (unit B ⟶ E) ≃ {s : ∀ x, E.M x // E.SectionOn Set.univ s ∧ E.Invariant s} where
  toFun t := ⟨underlying t, ⟨fun x _ => underlying_good t x, by simp⟩,
    fun g _ => underlying_equiv t g rfl⟩
  invFun s := ofInvariant s.val (fun x => s.property.1.1 x trivial) s.property.2
  left_inv _ := unit_hom_ext fun x => underlying_ofInvariant _ _ _ x
  right_inv _ := Subtype.ext (funext fun x => underlying_ofInvariant _ _ _ x)

/-- A family of germs descends uniquely exactly when it is a section and
obeys the transport equation. -/
theorem descends_iff (E : ESheaf B) (s : ∀ x, E.M x) :
    (∃! t : unit B ⟶ E, ∀ x, underlying t x = s x) ↔
      E.SectionOn Set.univ s ∧ E.Invariant s := by
  constructor
  · rintro ⟨t, ht, _⟩
    rw [← funext ht]
    exact (sectionEquiv E t).property
  · intro h
    let t := (sectionEquiv E).symm ⟨s, h⟩
    have ht : ∀ x, underlying t x = s x :=
      fun x => underlying_ofInvariant s (fun y => h.1.1 y trivial) h.2 x
    exact ⟨t, ht, fun v hv => unit_hom_ext fun x => (hv x).trans (ht x).symm⟩

/-- On the underlying space the family is a section already. Only equivariance remains. -/
theorem section_descends_iff {s : ∀ x, E.M x} (hs : E.SectionOn Set.univ s) :
    (∃! t : unit B ⟶ E, ∀ x, underlying t x = s x) ↔
      ∀ (g : G) (x : X), s (g • x) = E.tr g rfl (s x) :=
  (descends_iff E s).trans (and_iff_right hs)

/-- The values of a section after extension of scalars are locally
represented by sections of the original sheaf. -/
def FiberSection (E : ESheaf B) (v : ∀ x, E.fiber x) : Prop :=
  ∀ x, ∃ s : ∀ y, E.M y, E.charts.good s x ∧ ∀ᶠ y in 𝓝 x, E.germ y (s y) = v y

def FiberInvariant (E : ESheaf B) (v : ∀ x, E.fiber x) : Prop :=
  ∀ (g : G) (x : X), v (g • x) = E.transport g rfl (v x)

theorem marked_section (t : unit B ⟶ E) : E.FiberSection (marked t) :=
  fun x => ⟨underlying t, underlying_good t x,
    Eventually.of_forall fun y => (underlying_marked t y).symm⟩

theorem marked_invariant (t : unit B ⟶ E) : E.FiberInvariant (marked t) := by
  intro g x
  rw [underlying_marked, underlying_marked, transport_germ, underlying_equiv t g rfl]

/-- At a fixed point every stabilizer element must fix the tensor. -/
theorem marked_fixed (t : unit B ⟶ E) (g : G) (p : g • x = x) :
    E.transport g p (marked t x) = marked t x := by
  rw [underlying_marked, transport_germ, ← underlying_equiv]

end ArithmeticTensor.ESheaf
