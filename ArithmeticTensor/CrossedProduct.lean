module

public import ArithmeticTensor.Covariant
public import Mathlib.Analysis.CStarAlgebra.lpSpace

/-!
# The full complex crossed product by a discrete group

Take the bounded product of operator algebras over *all* covariant
pairs in a fixed Hilbert space universe. The closed linear span of the
families (π(f) U_g) is a C⋆-algebra. Thus the norm is the universal
operator norm, and the construction needs no unit in C₀(X, ℂ).
-/

@[expose] public section

open scoped ZeroAtInfty ENNReal
noncomputable section
universe u v

namespace ArithmeticTensor.Crossed

variable (G : Type u) (X : Type v) [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- A Hilbert space together with a covariant pair. Using the same universe
for the group and Hilbert spaces includes every regular orbit representation. -/
structure Model where
  space : Type u
  [normed : NormedAddCommGroup space]
  [inner : InnerProductSpace ℂ space]
  [complete : CompleteSpace space]
  pair : Pair G X space

attribute [instance] Model.normed Model.inner Model.complete

abbrev Ambient := lp (fun P : Model G X => P.space →L[ℂ] P.space) ∞

variable {G X}

/-- The common monomial in the bounded product. -/
def family (g : G) (f : C₀(X, ℂ)) : Ambient G X :=
  ⟨fun P => P.pair.term g f, memℓp_infty ⟨‖f‖, by
    rintro _ ⟨P, rfl⟩
    exact P.pair.norm_term_le g f⟩⟩

theorem family_mul (g k : G) (f h : C₀(X, ℂ)) :
    family g f * family k h = family (g * k) (f * translate g h) :=
  lp.ext (funext fun P => P.pair.term_mul g k f h)

theorem family_star (g : G) (f : C₀(X, ℂ)) :
    star (family g f) = family g⁻¹ (translate g⁻¹ (star f)) :=
  lp.ext (funext fun P => P.pair.term_star g f)

variable (G X)

def terms : Set (Ambient G X) := Set.range fun p : G × C₀(X, ℂ) => family p.1 p.2

def sums : Submodule ℂ (Ambient G X) := Submodule.span ℂ (terms G X)

variable {G X}

theorem family_mem (g : G) (f : C₀(X, ℂ)) : family g f ∈ sums G X :=
  Submodule.subset_span (s := terms G X) ⟨(g, f), rfl⟩

private theorem family_mul_mem (g : G) (f : C₀(X, ℂ)) {b : Ambient G X}
    (hb : b ∈ sums G X) : family g f * b ∈ sums G X := by
  induction hb using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨k, h⟩, rfl⟩ := hy
    rw [family_mul]
    exact family_mem _ _
  | zero => rw [mul_zero]; exact (sums G X).zero_mem
  | add a b _ _ ha hb => rw [mul_add]; exact (sums G X).add_mem ha hb
  | smul r a _ ha => rw [mul_smul_comm]; exact (sums G X).smul_mem r ha

variable (G X)

/-- The finite sums form a nonunital complex star algebra. -/
def algebraic : NonUnitalStarSubalgebra ℂ (Ambient G X) where
  carrier := sums G X
  add_mem' := (sums G X).add_mem
  zero_mem' := (sums G X).zero_mem
  smul_mem' r _ hx := (sums G X).smul_mem r hx
  mul_mem' {a b} ha hb := by
    change a * b ∈ sums G X
    change a ∈ sums G X at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨g, f⟩, rfl⟩ := hx
      exact family_mul_mem g f hb
    | zero => rw [zero_mul]; exact (sums G X).zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact (sums G X).add_mem hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact (sums G X).smul_mem r hx
  star_mem' {a} ha := by
    change star a ∈ sums G X
    change a ∈ sums G X at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨g, f⟩, rfl⟩ := hx
      rw [family_star]
      exact family_mem _ _
    | zero => rw [star_zero]; exact (sums G X).zero_mem
    | add x y _ _ hx hy => rw [star_add]; exact (sums G X).add_mem hx hy
    | smul r x _ hx => rw [star_smul]; exact (sums G X).smul_mem _ hx

/-- The full crossed product C₀(X, ℂ) ⋊ G. -/
def Full := ↥(algebraic G X).topologicalClosure

instance fullCStar : NonUnitalCStarAlgebra (Full G X) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (algebraic G X).topologicalClosure
    (h_closed := (algebraic G X).isClosed_topologicalClosure)

variable {G X}

def val (x : Full G X) : Ambient G X := x.val

theorem val_injective : Function.Injective (val (G := G) (X := X)) :=
  fun _ _ h => Subtype.ext h

def monomial (g : G) (f : C₀(X, ℂ)) : Full G X :=
  ⟨family g f, (algebraic G X).le_topologicalClosure (family_mem g f)⟩

theorem monomial_mul (g k : G) (f h : C₀(X, ℂ)) :
    monomial g f * monomial k h = monomial (g * k) (f * translate g h) :=
  val_injective (family_mul g k f h)

theorem monomial_star (g : G) (f : C₀(X, ℂ)) :
    star (monomial g f) = monomial g⁻¹ (translate g⁻¹ (star f)) :=
  val_injective (family_star g f)

theorem norm_monomial_le (g : G) (f : C₀(X, ℂ)) : ‖monomial g f‖ ≤ ‖f‖ :=
  lp.norm_le_of_forall_le (f := family g f) (norm_nonneg _) fun P => P.pair.norm_term_le g f

/-- Induction on the norm closure of the finite sums. -/
theorem full_induction {p : Full G X → Prop} (closed : IsClosed {a | p a})
    (hz : p 0) (ha : ∀ a b, p a → p b → p (a + b))
    (hs : ∀ (r : ℂ) a, p a → p (r • a)) (hm : ∀ g f, p (monomial g f)) (x : Full G X) :
    p x := by
  let S : Set (Ambient G X) := val '' {a : Full G X | p a}
  have hc : IsClosed S :=
    (algebraic G X).isClosed_topologicalClosure.isClosedMap_subtypeVal _ closed
  have hi : (algebraic G X : Set (Ambient G X)) ⊆ S := by
    intro a h
    change a ∈ Submodule.span ℂ (terms G X) at h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨g, f⟩, rfl⟩ := hy
      exact ⟨_, hm g f, rfl⟩
    | zero => exact ⟨_, hz, rfl⟩
    | add a b _ _ h₁ h₂ =>
      obtain ⟨a, h₁, rfl⟩ := h₁
      obtain ⟨b, h₂, rfl⟩ := h₂
      exact ⟨_, ha a b h₁ h₂, rfl⟩
    | smul r a _ h₁ =>
      obtain ⟨a, h₁, rfl⟩ := h₁
      exact ⟨_, hs r a h₁, rfl⟩
  obtain ⟨y, hy, he⟩ := closure_minimal hi hc (show val x ∈ closure _ from x.property)
  exact (val_injective he : y = x) ▸ (show p y from hy)

end ArithmeticTensor.Crossed
