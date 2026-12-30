module

public import Mathlib.Algebra.Category.ModuleCat.Semi
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Equivariant sheaves in the étale description

We specify stalks and say which families of germs are sections near a point.
A section through every germ and open agreement are the two étale space
conditions. Sections on an open set glue uniquely by pointwise gluing.
The arrows in the action groupoid are written as a multiplier and an
equality, so no equality of different stalk types is required.
-/

@[expose] public section

open Filter Topology CategoryTheory
noncomputable section
universe u

namespace ArithmeticTensor

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R]

/-- Local sections of an étale space with fibers M. The values of a family
away from the neighborhood under consideration are immaterial. -/
structure Charts (M : X → Type u) where
  good : (∀ x, M x) → X → Prop
  congr {s t x} : good s x → (∀ᶠ y in 𝓝 x, s y = t y) → good t x
  nearby {s x} : good s x → ∀ᶠ y in 𝓝 x, good s y
  extend {x} (v : M x) : ∃ s, good s x ∧ s x = v
  agree {s t x} : good s x → good t x → s x = t x → ∀ᶠ y in 𝓝 x, s y = t y

/-- A sheaf of commutative semirings with equivariant evaluation into R. -/
structure Scalars (R : Type) (G X : Type u) [CommSemiring R] [Group G]
    [TopologicalSpace X] [MulAction G X] where
  O : X → Type u
  [ring : ∀ x, CommSemiring (O x)]
  charts : Charts O
  zero (x) : charts.good (fun _ => 0) x
  one (x) : charts.good (fun _ => 1) x
  add {s t x} : charts.good s x → charts.good t x → charts.good (fun y => s y + t y) x
  mul {s t x} : charts.good s x → charts.good t x → charts.good (fun y => s y * t y) x
  tr (g : G) {x y : X} : g • x = y → O x →+* O y
  tr_one (x) (a : O x) : tr 1 (one_smul G x) a = a
  tr_mul (g k : G) {x y z : X} (p : g • x = y) (q : k • y = z) (a : O x) :
    tr k q (tr g p a) = tr (k * g) (by rw [mul_smul, p, q]) a
  tr_good (g : G) {s x} : charts.good s (g⁻¹ • x) →
    charts.good (fun y => tr g (smul_inv_smul g y) (s (g⁻¹ • y))) x
  ev (x) : O x →+* R
  ev_tr (g : G) {x y : X} (p : g • x = y) (a : O x) : ev y (tr g p a) = ev x a

attribute [instance] Scalars.ring

/-- All equivariant semimodule sheaves, with no rank or local freeness condition. -/
structure ESheaf (B : Scalars R G X) where
  M : X → Type u
  [addMon : ∀ x, AddCommMonoid (M x)]
  [mod : ∀ x, Module (B.O x) (M x)]
  charts : Charts M
  zero (x) : charts.good (fun _ => 0) x
  add {s t x} : charts.good s x → charts.good t x → charts.good (fun y => s y + t y) x
  scale {c s x} : B.charts.good c x → charts.good s x → charts.good (fun y => c y • s y) x
  tr (g : G) {x y : X} (p : g • x = y) : M x →ₛₗ[B.tr g p] M y
  tr_one (x) (a : M x) : tr 1 (one_smul G x) a = a
  tr_mul (g k : G) {x y z : X} (p : g • x = y) (q : k • y = z) (a : M x) :
    tr k q (tr g p a) = tr (k * g) (by rw [mul_smul, p, q]) a
  tr_good (g : G) {s x} : charts.good s (g⁻¹ • x) →
    charts.good (fun y => tr g (smul_inv_smul g y) (s (g⁻¹ • y))) x

attribute [instance] ESheaf.addMon ESheaf.mod

namespace ESheaf

variable {B : Scalars R G X}

/-- The structure sheaf, which is the tensor unit. -/
abbrev unit (B : Scalars R G X) : ESheaf B where
  M := B.O
  charts := B.charts
  zero := B.zero
  add := B.add
  scale := B.mul
  tr g _ _ p := { B.tr g p with map_smul' := fun r a => map_mul (B.tr g p) r a }
  tr_one := B.tr_one
  tr_mul := B.tr_mul
  tr_good := B.tr_good

/-- Equivariant stalkwise linear maps taking local sections to local sections. -/
@[ext] structure Hom (E F : ESheaf B) where
  app (x) : E.M x →ₗ[B.O x] F.M x
  good {s x} : E.charts.good s x → F.charts.good (fun y => app y (s y)) x
  equiv (g : G) {x y : X} (p : g • x = y) (m : E.M x) :
    app y (E.tr g p m) = F.tr g p (app x m)

instance : Category (ESheaf B) where
  Hom := Hom
  id E := ⟨fun _ => LinearMap.id, fun h => h, fun _ _ _ _ _ => rfl⟩
  comp f h := ⟨fun x => (h.app x).comp (f.app x), fun hs => h.good (f.good hs),
    fun g _ _ p m => by simp only [LinearMap.comp_apply, f.equiv, h.equiv]⟩

/-- Sections are encoded by total families extended by zero off the open. -/
def SectionOn (E : ESheaf B) (U : Set X) (s : ∀ x, E.M x) : Prop :=
  (∀ x ∈ U, E.charts.good s x) ∧ ∀ x ∉ U, s x = 0

/-- The sheaf axiom for arbitrary open covers, including the empty cover. -/
theorem glue (E : ESheaf B) {I : Type*} (U : I → Set X) (ho : ∀ i, IsOpen (U i))
    (s : I → ∀ x, E.M x) (hs : ∀ i, E.SectionOn (U i) (s i))
    (h : ∀ i j x, x ∈ U i → x ∈ U j → s i x = s j x) :
    ∃! t, E.SectionOn (⋃ i, U i) t ∧ ∀ i x, x ∈ U i → t x = s i x := by
  classical
  let t (x : X) := if hx : ∃ i, x ∈ U i then s hx.choose x else 0
  have ht (i) (x) (hx : x ∈ U i) : t x = s i x := by
    have he : ∃ j, x ∈ U j := ⟨i, hx⟩
    exact (dite_eq_left he).trans (h _ i x he.choose_spec hx)
  have hz (x) (hx : x ∉ ⋃ i, U i) : t x = 0 := dite_eq_right (mt Set.mem_iUnion.mpr hx)
  refine ⟨t, ⟨⟨?_, hz⟩, ht⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact E.charts.congr ((hs i).1 x hi) (((ho i).eventually_mem hi).mono
      fun y hy => (ht i y hy).symm)
  · rintro u ⟨hu, h'⟩
    funext x
    by_cases hx : x ∈ ⋃ i, U i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact (h' i x hi).trans (ht i x hi).symm
    · exact (hu.2 x hx).trans (hz x hx).symm

end ESheaf
end ArithmeticTensor
