module

public import ArithmeticTensor.FiberDescent
public import ArithmeticTensor.TensorFrame
public import ArithmeticTensor.DualFiber
public import ArithmeticTensor.TensorStabilizer

/-!
# Descent for finite tensor products

Use the same parenthesized, labelled products as in the page 8 stabilizer.
Diagonal transport is defined factor by factor both on stalks and after
scalar extension. The descent laws apply to arbitrary sums of pure tensors.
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

variable [ContinuousConstSMul G X]

/-- Evaluated transport is the tensor product of the transports under
the canonical fiber comparison. -/
theorem transport_tensor (g : G) (p : g • x = y) (t : E.fiber x ⊗[R] F.fiber x) :
    (tensor E F).transport g p (tensorComparison E F x t) =
      tensorComparison E F y (TensorProduct.map (E.transport g p) (F.transport g p) t) :=
  LinearMap.congr_fun (((isTensor_iff_square _).mp (shift_isTensor B g p)).2 E F) t

namespace Word

variable {I : Type*} (D : I → ESheaf B)

/-- The tensor product of semilinear transports on the stalks. -/
def diagonal (g : G) (p : g • x = y) :
    (w : Word I) → (w.obj D).M x →ₛₗ[B.tr g p] (w.obj D).M y
  | empty => (unit B).tr g p
  | factor i => (D i).tr g p
  | prod a b => TensorProduct.map (a.diagonal g p) (b.diagonal g p)

theorem diagonal_eq (g : G) (p : g • x = y) (w : Word I) :
    w.diagonal D g p = (w.obj D).tr g p := by
  induction w with
  | empty | factor => rfl
  | prod a b ha hb =>
    rw [diagonal, ha, hb]
    rfl

/-- Diagonal action on evaluated fibers with the canonical comparisons
inserted at each tensor product. -/
def fiberDiagonal (g : G) (p : g • x = y) :
    (w : Word I) → (w.obj D).fiber x →ₗ[R] (w.obj D).fiber y
  | empty => (unit B).transport g p
  | factor i => (D i).transport g p
  | prod a b => (tensorComparison (a.obj D) (b.obj D) y).toLinearMap.comp
      ((TensorProduct.map (a.fiberDiagonal g p) (b.fiberDiagonal g p)).comp
        (tensorComparison (a.obj D) (b.obj D) x).symm.toLinearMap)

theorem fiberDiagonal_eq (g : G) (p : g • x = y) (w : Word I) :
    w.fiberDiagonal D g p = (w.obj D).transport g p := by
  induction w with
  | empty | factor => rfl
  | prod a b ha hb =>
    rw [fiberDiagonal, ha, hb]
    apply LinearMap.ext
    intro v
    obtain ⟨t, rfl⟩ := (tensorComparison (a.obj D) (b.obj D) x).surjective v
    change tensorComparison (a.obj D) (b.obj D) y
      (TensorProduct.map ((a.obj D).transport g p) ((b.obj D).transport g p)
        ((tensorComparison (a.obj D) (b.obj D) x).symm
          (tensorComparison (a.obj D) (b.obj D) x t))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact (transport_tensor g p t).symm

/-- The page 2 criterion on all semimodule sheaves. -/
theorem tensor_descends_iff (w : Word I) (s : ∀ x, (w.obj D).M x) :
    (∃! t : unit B ⟶ w.obj D, ∀ x, underlying t x = s x) ↔
      (w.obj D).SectionOn Set.univ s ∧
        ∀ (g : G) (x : X), s (g • x) = w.diagonal D g rfl (s x) := by
  simp only [diagonal_eq]
  exact descends_iff _ s

theorem finite_obj (h : ∀ i, finiteLocallyFree B (D i)) (w : Word I) :
    finiteLocallyFree B (w.obj D) := by
  induction w with
  | empty => exact finiteLocallyFree_unit B
  | factor i => exact h i
  | prod a b ha hb => exact finiteLocallyFree_tensor ha hb

/-- Necessity on evaluated fibers needs no finiteness assumption. -/
theorem marked_diagonal (w : Word I) (t : unit B ⟶ w.obj D)
    (g : G) (x : X) : marked t (g • x) = w.fiberDiagonal D g rfl (marked t x) := by
  rw [fiberDiagonal_eq]
  exact marked_invariant t g x

variable [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]

theorem evaluated_descends_iff (D : I → ESheaf (ContinuousScalars.base R G X))
    (h : ∀ i, finiteLocallyFree _ (D i)) (w : Word I) (v : ∀ x, (w.obj D).fiber x) :
    (∃! t : unit _ ⟶ w.obj D, ∀ x, marked t x = v x) ↔
      (w.obj D).FiberSection v ∧
        ∀ (g : G) (x : X), v (g • x) = w.fiberDiagonal D g rfl (v x) := by
  simp only [fiberDiagonal_eq]
  exact fiber_descends_iff (w.finite_obj D h) v

end Word

end ArithmeticTensor.ESheaf
