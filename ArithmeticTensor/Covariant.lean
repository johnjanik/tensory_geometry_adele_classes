module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Covariant Hilbert space representations (page 2)

For a discrete group of homeomorphisms the coefficient algebra is the
complex C₀ algebra, acted on by inverse pullback. The unitary operators
are separate from this generally nonunital algebra.
-/

@[expose] public section

open scoped ZeroAtInfty
noncomputable section

namespace ArithmeticTensor.Crossed

variable {G X H : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- The inverse in this formula makes pullback a left action. -/
def translate (g : G) : C₀(X, ℂ) →⋆ₙₐ[ℂ] C₀(X, ℂ) where
  __ := ZeroAtInftyContinuousMap.compNonUnitalAlgHom (R := ℂ)
    (Homeomorph.smul (α := X) g⁻¹).toCocompactMap
  map_star' _ := rfl

@[simp] theorem translate_apply (g : G) (f : C₀(X, ℂ)) (x : X) :
    translate g f x = f (g⁻¹ • x) := rfl

@[simp] theorem translate_one (f : C₀(X, ℂ)) : translate (1 : G) f = f := by
  ext x
  simp

theorem translate_mul (g k : G) (f : C₀(X, ℂ)) :
    translate (g * k) f = translate g (translate k f) := by
  ext x
  simp only [translate_apply, mul_inv_rev, mul_smul]

@[simp] theorem translate_inv (g : G) (f : C₀(X, ℂ)) :
    translate g⁻¹ (translate g f) = f := by
  rw [← translate_mul, inv_mul_cancel, translate_one]

theorem norm_translate (g : G) (f : C₀(X, ℂ)) : ‖translate g f‖ = ‖f‖ := by
  refine le_antisymm (NonUnitalStarAlgHom.norm_apply_le _ _) ?_
  simpa only [translate_inv] using
    NonUnitalStarAlgHom.norm_apply_le (translate g⁻¹) (translate g f)

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A possibly degenerate covariant pair. Nondegeneracy is imposed for
the inverse correspondence with representations of the crossed product. -/
@[ext] structure Pair (G X H : Type*) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  π : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H)
  U : G →* unitary (H →L[ℂ] H)
  commute (g : G) (f : C₀(X, ℂ)) : (U g).val * π f = π (translate g f) * (U g).val

namespace Pair

variable (P : Pair G X H)

abbrev op (g : G) := (P.U g).val

@[simp] theorem op_one : P.op 1 = 1 := by rw [op, map_one]; rfl

theorem op_mul (g k : G) : P.op (g * k) = P.op g * P.op k := by
  rw [op, map_mul]
  rfl

theorem op_inv (g : G) : P.op g⁻¹ = star (P.op g) := by
  rw [op, map_inv]
  rfl

@[simp] theorem op_mul_inv (g : G) : P.op g * P.op g⁻¹ = 1 := by
  rw [← op_mul, mul_inv_cancel, op_one]

@[simp] theorem op_inv_mul (g : G) : P.op g⁻¹ * P.op g = 1 := by
  rw [← op_mul, inv_mul_cancel, op_one]

/-- The conjugation equation on page 2. -/
theorem covariance (g : G) (f : C₀(X, ℂ)) :
    P.op g * P.π f * P.op g⁻¹ = P.π (translate g f) := by
  rw [P.commute, mul_assoc, op_mul_inv, mul_one]

/-- The operator assigned to f δ_g. -/
def term (g : G) (f : C₀(X, ℂ)) := P.π f * P.op g

theorem norm_term_le (g : G) (f : C₀(X, ℂ)) : ‖P.term g f‖ ≤ ‖f‖ :=
  (CStarRing.norm_mul_coe_unitary (P.π f) (P.U g)).le.trans
    (NonUnitalStarAlgHom.norm_apply_le P.π f)

theorem term_mul (g k : G) (f h : C₀(X, ℂ)) :
    P.term g f * P.term k h = P.term (g * k) (f * translate g h) := by
  unfold term
  rw [mul_assoc, ← mul_assoc (P.op g), P.commute, map_mul, op_mul]
  simp only [mul_assoc, op]

theorem term_star (g : G) (f : C₀(X, ℂ)) :
    star (P.term g f) = P.term g⁻¹ (translate g⁻¹ (star f)) := by
  unfold term
  rw [star_mul, ← op_inv, ← map_star, P.commute]

theorem shift_term (g k : G) (f : C₀(X, ℂ)) :
    P.op g * P.term k f = P.term (g * k) (translate g f) := by
  unfold term
  rw [← mul_assoc, P.commute, op_mul, mul_assoc]

end Pair
end ArithmeticTensor.Crossed
