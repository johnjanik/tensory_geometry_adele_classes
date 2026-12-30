module

public import ArithmeticTensor.FunctionInfinity
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Full adèles of a global function field

Use the cofinite restricted product of the completions at all places,
with respect to their open rings of integers. The only dependence of
the diagonal embedding on the function field hypothesis is the theorem
on finiteness of poles. No separability hypothesis is required.
-/

@[expose] public section

open Filter
open scoped RestrictedProduct
noncomputable section

namespace ArithmeticTensor.FunctionAdeles

variable (F : Type*) [Field F] [Finite F]
variable {K : Type*} [Field K] [Algebra F K]

namespace Place

variable (v : Place K)

/-- The completed field at a place of K. -/
abbrev Completion := v.abv.Completion

/-- The closed unit ball in a completed field. -/
def integers : Subring v.Completion where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    have := ultrametric_completion F v.abv
    exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  mul_mem' {x y} hx hy := by
    change ‖x * y‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg y) hx).trans hy
  neg_mem' {x} hx := by
    change ‖-x‖ ≤ 1
    rwa [norm_neg]

theorem mem_integers (x : v.Completion) : x ∈ v.integers F ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem isOpen_integers : IsOpen (v.integers F : Set v.Completion) := by
  have := ultrametric_completion F v.abv
  have e : (v.integers F : Set v.Completion) = Metric.closedBall 0 1 := by
    ext x
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Iff.rfl
  rw [e]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

theorem principal_mem (x : K) :
    algebraMap K v.Completion x ∈ v.integers F ↔ v.abv x ≤ 1 := by
  rw [mem_integers, norm_diagonal]

end Place

/-- The restricted product includes every place, also those over infinity. -/
def AdeleRing (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K] :=
  Πʳ v : Place K, [v.Completion, v.integers F]

namespace AdeleRing

variable (K)

instance : CommRing (AdeleRing F K) :=
  inferInstanceAs (CommRing (Πʳ v : Place K, [v.Completion, v.integers F]))

instance : TopologicalSpace (AdeleRing F K) :=
  inferInstanceAs (TopologicalSpace (Πʳ v : Place K, [v.Completion, v.integers F]))

instance : T2Space (AdeleRing F K) :=
  inferInstanceAs (T2Space (Πʳ v : Place K, [v.Completion, v.integers F]))

instance : IsTopologicalRing (AdeleRing F K) := by
  have : Fact (∀ v : Place K, IsOpen (v.integers F : Set v.Completion)) :=
    ⟨fun v => v.isOpen_integers F⟩
  exact inferInstanceAs (IsTopologicalRing (Πʳ v : Place K, [v.Completion, v.integers F]))

instance : DFunLike (AdeleRing F K) (Place K) Place.Completion where
  coe a := a.val
  coe_injective _ _ := Subtype.ext

variable {F K}

@[ext] theorem ext {a b : AdeleRing F K} (h : ∀ v, a v = b v) : a = b :=
  DFunLike.ext a b h

theorem integral_almost_everywhere (a : AdeleRing F K) :
    ∀ᶠ v in cofinite, a v ∈ v.integers F := a.property

def coord (F : Type*) [Field F] [Finite F] [Algebra F K] (v : Place K) :
    AdeleRing F K →+* v.Completion where
  toFun a := a v
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable (F K)

theorem continuous_coord (v : Place K) : Continuous (coord F v) :=
  RestrictedProduct.continuous_eval v

variable [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

/-- The diagonal is defined on the whole field since the exceptions to
integrality are precisely the finitely many poles of the element. -/
def diagonal : K →+* AdeleRing F K where
  toFun k := ⟨fun v => algebraMap K v.Completion k, by
    simp only [eventually_cofinite, SetLike.mem_coe, Place.principal_mem, not_le]
    exact finite_poles F k⟩
  map_one' := ext fun v => map_one (algebraMap K v.Completion)
  map_zero' := ext fun v => map_zero (algebraMap K v.Completion)
  map_add' x y := ext fun v => map_add (algebraMap K v.Completion) x y
  map_mul' x y := ext fun v => map_mul (algebraMap K v.Completion) x y

instance : Algebra K (AdeleRing F K) := (diagonal F K).toAlgebra

@[simp] theorem algebraMap_apply (k : K) (v : Place K) :
    algebraMap K (AdeleRing F K) k v = algebraMap K v.Completion k := rfl

theorem algebraMap_injective : Function.Injective (algebraMap K (AdeleRing F K)) := by
  obtain ⟨v, _⟩ := infinity_nonempty F K
  intro x y e
  exact (algebraMap K v.Completion).injective (congrArg (coord F v) e)

instance : Nontrivial (AdeleRing F K) := (algebraMap_injective F K).nontrivial

variable {F K}

theorem smul_apply (k : Kˣ) (a : AdeleRing F K) (v : Place K) :
    (k • a) v = algebraMap K v.Completion k.val * a v := by
  rw [Units.smul_def, Algebra.smul_def]
  rfl

theorem continuous_multiplier (k : Kˣ) :
    Continuous (fun a : AdeleRing F K => k • a) := by
  simp only [Units.smul_def, Algebra.smul_def]
  exact continuous_const.mul continuous_id

end AdeleRing
end ArithmeticTensor.FunctionAdeles
