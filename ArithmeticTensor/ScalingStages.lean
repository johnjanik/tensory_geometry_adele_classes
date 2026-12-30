module

public import ArithmeticTensor.ScalingCharacters
public import Mathlib.Topology.Germ

/-!
# Integral charts as representatives of Scaling Site stalks

A stalk element is represented by a positive label and a global finite
maximum of integral affine functions. At a fixed label, equality is exactly
equality on some neighborhood of its location. The semiring operations
are the ones from the inverse image of the internal structure sheaf.
-/

@[expose] public section

open CategoryTheory Opposite Filter Topology
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite

open SiteGeometry

def charts : Subsemiring (Ray → TropicalReal) where
  carrier := {g | Chart g}
  zero_mem' := Chart.zero
  one_mem' := Chart.one
  add_mem' := Chart.sup
  mul_mem' := Chart.mul

def chartOn (U : Domain) : charts →+* functions U where
  toFun g := ⟨fun t => g.val t.val, fun _ => ⟨whole, g.val, trivial, g.property, fun _ _ => rfl⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def rescale (n : ℕ+) : charts →+* charts where
  toFun g := ⟨g.val ∘ dil n, Chart.pull g.property n⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Multiplication by a positive factor transports neighborhoods in both directions. -/
theorem rescale_eq_iff {r : Ray} (hr : r ≠ 0) (t : Ray) (f g : Ray → TropicalReal) :
    (fun s => f (r * s)) =ᶠ[𝓝 t] (fun s => g (r * s)) ↔ f =ᶠ[𝓝 (r * t)] g := by
  constructor
  · intro h
    have ht : Tendsto (fun s : Ray => r⁻¹ * s) (𝓝 (r * t)) (𝓝 t) := by
      have hc : Continuous (fun s : Ray => r⁻¹ * s) := continuous_const.mul continuous_id
      simpa only [inv_mul_cancel_left₀ hr] using hc.tendsto (r * t)
    simpa only [Function.comp_def, mul_inv_cancel_left₀ hr] using h.comp_tendsto ht
  · intro h
    exact h.comp_tendsto (((continuous_const (y := r)).mul continuous_id').tendsto t)

/-- Sheafifying the representable is necessary for the open-cover topology. -/
abbrev generator (U : Domain) : Sets := (presheafToSheaf topology Type).obj (yoneda.obj U)

def universal (U : Domain) : (generator U).obj.obj (op U) :=
  (toSheafify topology (yoneda.obj U)).app (op U) (𝟙 U)

def sectionsAt (U : Domain) : (generator U ⟶ scalars.obj) ≃+* functions U where
  toEquiv := ((sheafificationAdjunction topology Type).homEquiv (yoneda.obj U) scalars.obj).trans
    yonedaEquiv
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

namespace Model

variable (A : Model) {U : Domain}

/-- Generalized section evaluation is a semiring homomorphism. -/
def atElement {P : Sets} (a : A.stalk P) : (P ⟶ scalars.obj) →+* A.stalk scalars.obj where
  toFun f := A.point.sheafFiber.map f a
  map_zero' := Topos.Scalars.eval_zero A.point.sheafFiber scalars a
  map_one' := Topos.Scalars.eval_one A.point.sheafFiber scalars a
  map_add' f g := Topos.Scalars.eval_add A.point.sheafFiber a f g
  map_mul' f g := Topos.Scalars.eval_mul A.point.sheafFiber a f g

def germHom (x : A.fiber.obj U) : functions U →+* A.stalk scalars.obj :=
  (A.atElement (P := generator U) (germ A.point (generator U).obj (X := U) x (universal U))).comp
    (sectionsAt U).symm.toRingHom

theorem germHom_apply (x : A.fiber.obj U) (s : functions U) :
    A.germHom x s = A.scalarGerm x s := by
  let f := (sectionsAt U).symm s
  have he : f.hom.app (op U) (universal U) = s := (sectionsAt U).apply_symm_apply s
  exact (A.point.toPresheafFiber_naturality_apply f.hom U x (universal U)).trans
    (congrArg (A.scalarGerm x) he)

def stage (x : A.H.Positive) : charts →+* A.stalk scalars.obj :=
  (A.germHom (A.global x)).comp (chartOn whole)

theorem stage_apply (x : A.H.Positive) (g : charts) :
    A.stage x g = A.scalarGerm (A.global x) (chartOn whole g) :=
  A.germHom_apply _ _

theorem stage_rescale (x : A.H.Positive) (n : ℕ+) (g : charts) :
    A.stage x (rescale n g) = A.stage (x.times n) g := by
  rw [stage_apply, stage_apply]
  exact A.point.toPresheafFiber_w_apply (scale n) (A.global x) scalars.obj.obj (chartOn whole g)

theorem stage_local (x : A.fiber.obj U) (s : functions U) (g : charts)
    (V : Domain) (hx : A.place x.val ∈ V.opens)
    (h : ∀ y : U.opens, y.val ∈ V.opens → s.val y = g.val y.val) :
    A.scalarGerm x s = A.stage x.val g := by
  rw [stage_apply, ← A.map_up U x]
  refine Eq.trans ?_ (A.point.toPresheafFiber_w_apply (up U) x scalars.obj.obj
    (chartOn whole g))
  apply A.germ_of_local_eq _ _ _ V hx
  intro y hy
  change s.val y = g.val (dil 1 y.val)
  rw [dil_one, h y hy]

theorem stage_cases (s : A.stalk scalars.obj) :
    ∃ (x : A.H.Positive) (g : charts), A.stage x g = s := by
  obtain ⟨U, x, f, rfl⟩ := A.point.toPresheafFiber_jointly_surjective (P := scalars.obj.obj) s
  change functions U at f
  obtain ⟨V, g, hx, hg, h⟩ := f.property (A.atLabel (U := U) x)
  exact ⟨x.val, ⟨g, hg⟩, (A.stage_local (U := U) x f ⟨g, hg⟩ V hx h).symm⟩

theorem stage_cases₂ (s t : A.stalk scalars.obj) :
    ∃ (x : A.H.Positive) (f g : charts), A.stage x f = s ∧ A.stage x g = t := by
  obtain ⟨x, f, rfl⟩ := A.stage_cases s
  obtain ⟨y, g, rfl⟩ := A.stage_cases t
  obtain ⟨z, m, n, rfl, rfl⟩ := x.common y
  exact ⟨z, rescale m f, rescale n g, A.stage_rescale z m f, A.stage_rescale z n g⟩

theorem stage_eq_iff (x : A.H.Positive) (f g : charts) :
    A.stage x f = A.stage x g ↔ f.val =ᶠ[𝓝 (A.place x)] g.val := by
  rw [stage_apply, stage_apply]
  constructor
  · intro h
    obtain ⟨V, k, y, hy, he⟩ := (A.point.toPresheafFiber_eq_iff' (P := scalars.obj.obj)
      whole (A.global x) (chartOn whole f) (chartOn whole g)).mp h
    change pull k (chartOn whole f) = pull k (chartOn whole g) at he
    have hx : A.place x = dil k.n (A.place y.val) := by
      have e : y.val.times k.n = x := congrArg Subtype.val hy
      rw [← e, place_times]
    rw [hx]
    apply (rescale_eq_iff (r := (k.n : ℕ)) (Nat.cast_ne_zero.mpr k.n.ne_zero) _ _ _).mp
    exact Filter.mem_of_superset (V.opens.isOpen.mem_nhds y.property) fun t ht =>
      congrArg (fun r : functions V => r.val ⟨t, ht⟩) he
  · intro h
    obtain ⟨v, hv, ho, hx⟩ := mem_nhds_iff.mp h
    exact A.germ_of_local_eq _ _ _ ⟨⟨v, ho⟩⟩ hx (fun _ ht => hv ht)

theorem character_stage (x : A.H.Positive) (g : charts) :
    A.character (A.stage x g) = g.val (A.place x) := by
  rw [stage_apply]
  exact A.character_germ _ _

variable {A} {B : Model}

/-- A morphism transports the label and leaves the integral chart unchanged. -/
theorem map_stage (f : A ⟶ B) (x : A.H.Positive) (g : charts) :
    (fibers.map f).app scalars.obj (A.stage x g) = B.stage (f.hom.onCone x) g := by
  rw [stage_apply, stage_apply]
  exact change_germ (points.map f).unop scalars.obj.obj (X := whole) (A.global x) (chartOn whole g)

end Model
end ArithmeticTensor.ScalingSite
