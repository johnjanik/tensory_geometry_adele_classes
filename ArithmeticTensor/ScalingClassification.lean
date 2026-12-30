module

public import ArithmeticTensor.ScalingModel

/-!
# Classification of Scaling Site points by located cones

Choose an element u over the whole space, and use the arithmetic
coordinates in which u has coordinate 1. Equivariance forces each
location to equal the corresponding rational coordinate times the
location of u. This gives a model of every point on *all* opens.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ScalingSite

open ArithmeticSite (RankGroup act weight)
open Opposite GrothendieckTopology.Point

variable (p : SitePoint) (u : p.fiber.obj whole)

def normalized : Model where
  H := (total_flat p).model u
  value := AddMonoidHom.mk' (fun x => ((x : ℚ) : ℝ) * (location p u : ℝ))
    (fun x y => by rw [AddSubgroup.coe_add, Rat.cast_add, add_mul])
  mono := by
    intro x y h
    exact mul_le_mul_of_nonneg_right
      (Rat.cast_le.mpr (show (x : ℚ) ≤ (y : ℚ) from h)) (location p u).val_nonneg

theorem location_coord (x : p.fiber.obj whole) :
    (normalized p u).place ((total_flat p).positiveEquiv u x) = location p x := by
  apply NNReal.coe_injective
  change ((total_flat p).coord u x : ℝ) * (location p u : ℝ) = (location p x : ℝ)
  obtain ⟨m, n, h⟩ := (total_flat p).fraction u x
  have he := congrArg (fun t : Ray => (t : ℝ))
    ((location_act p x n).symm.trans ((congrArg (location p) h).trans (location_act p u m)))
  simp only [dil, NNReal.coe_mul, NNReal.coe_natCast] at he
  rw [(total_flat p).coord_eq u x m n h, weight, weight, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_natCast, div_mul_eq_mul_div, ← he, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.ne_zero)]

def localCoordinate (U : Domain) (x : p.fiber.obj U) : (normalized p u).fiber.obj U :=
  ⟨(total_flat p).positiveEquiv u (push p U x), by
    rw [location_coord]
    exact (lives_iff p _ U).mp ⟨x, rfl⟩⟩

theorem localCoordinate_bijective (U : Domain) : Function.Bijective (localCoordinate p u U) := by
  constructor
  · exact fun _ _ h => push_injective p U
      (((total_flat p).positiveEquiv u).injective (congrArg Subtype.val h))
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := ((total_flat p).positiveEquiv u).surjective y
    have hloc : location p x ∈ U.opens := (location_coord p u x) ▸ hy
    obtain ⟨a, rfl⟩ := (lives_iff p x U).mpr hloc
    exact ⟨a, rfl⟩

def coordinateIso : p.fiber ≅ (normalized p u).fiber :=
  NatIso.ofComponents (fun U => (Equiv.ofBijective _ (localCoordinate_bijective p u U)).toIso)
    (by
      intro U V f
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      change (total_flat p).positiveEquiv u (push p V (p.fiber.map f x)) =
        ((total_flat p).positiveEquiv u (push p U x)).times f.n
      rw [push_map]
      exact (total_flat p).positive_act u f.n (push p U x))

def normalizedIso : (normalized p u).point ≅ p where
  hom := ⟨(coordinateIso p u).hom⟩
  inv := ⟨(coordinateIso p u).inv⟩
  hom_inv_id := hom_ext (coordinateIso p u).inv_hom_id
  inv_hom_id := hom_ext (coordinateIso p u).hom_inv_id

theorem exists_model : ∃ A : Model, Nonempty (A.point ≅ p) := by
  obtain ⟨x⟩ := (total_flat p).inhabited
  exact ⟨normalized p x, ⟨normalizedIso p x⟩⟩

instance : Model.points.EssSurj where
  mem_essImage q := by
    obtain ⟨A, ⟨e⟩⟩ := exists_model q.unop
    exact ⟨A, ⟨e.symm.op⟩⟩

instance : Model.points.IsEquivalence := {}

/-- Mathlib reverses the direction of maps of site fibers. -/
def classification : Model ≌ SitePointᵒᵖ := Model.points.asEquivalence

end ArithmeticTensor.ScalingSite
