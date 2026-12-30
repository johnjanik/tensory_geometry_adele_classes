module

public import ArithmeticTensor.ScalingGlobal
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Finite free semilinear maps and linearization (page 6)

The coordinatewise scalar map exhibits the base change of a finite free
semimodule by its universal property. The matrix of a system is the
resulting linear isomorphism. Rectangular intertwiners correspond to
all linear maps commuting with the semilinear operators.
-/

@[expose] public section

open Matrix CategoryTheory
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.FiniteFree
namespace System

variable {I M R : Type} [Monoid M] [CommSemiring R] {σ : M → R →+* R}

def twist (φ : R →+* R) : (I → R) →ₛₗ[φ] (I → R) where
  toFun v := φ ∘ v
  map_add' _ _ := funext fun _ => map_add φ _ _
  map_smul' _ _ := funext fun _ => map_mul φ _ _

theorem twist_basis [DecidableEq I] (φ : R →+* R) (i : I) :
    twist φ (Pi.single i 1) = Pi.single i 1 := by
  funext j
  change φ ((Pi.single i 1 : I → R) j) = _
  simp [Pi.single_apply, apply_ite φ]

theorem expansion [DecidableEq I] [Fintype I] (v : I → R) :
    ∑ i, v i • Pi.single i (1 : R) = v := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro i _ h; simp [Ne.symm h]

theorem base_change [DecidableEq I] [Fintype I] (φ : R →+* R)
    {V : Type*} [AddCommMonoid V] [Module R V] (f : (I → R) →ₛₗ[φ] V) :
    ∃! g : (I → R) →ₗ[R] V, ∀ v, g (twist φ v) = f v := by
  let g : (I → R) →ₗ[R] V := {
    toFun v := ∑ i, v i • f (Pi.single i 1)
    map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' a v := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply] }
  refine ⟨g, fun v => ?_, fun l hl => ?_⟩
  · have e := congrArg f (expansion v)
    simp only [map_sum, map_smulₛₗ] at e
    exact e
  · apply LinearMap.ext
    intro v
    have e (i : I) : l (Pi.single i 1) = f (Pi.single i 1) := by
      simpa only [twist_basis] using hl (Pi.single i 1)
    have h := congrArg l (expansion v)
    simp only [map_sum, map_smul, e] at h
    exact h.symm

variable (X : System M R σ)

def linearization (m : M) : (X.I → R) ≃ₗ[R] (X.I → R) :=
  LinearEquiv.ofLinearMap (X.A m).mulVecLin (X.unit m).unit.inv.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, show X.A m * (X.unit m).unit.inv = 1 from
      (X.unit m).unit.val_inv, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, show (X.unit m).unit.inv * X.A m = 1 from
      (X.unit m).unit.inv_val, Matrix.mulVecLin_one])

def semilinear (m : M) : (X.I → R) →ₛₗ[σ m] (X.I → R) :=
  (X.linearization m).toLinearMap.comp (twist (σ m))

theorem semilinear_apply (m : M) (v : X.I → R) :
    X.semilinear m v = X.A m *ᵥ (σ m ∘ v) := rfl

theorem semilinear_one (h : ∀ x, σ 1 x = x) (v : X.I → R) :
    X.semilinear 1 v = v := by
  rw [semilinear_apply, X.one, one_mulVec]
  exact funext fun _ => h _

theorem semilinear_mul (h : ∀ m n x, σ (m*n) x = σ m (σ n x))
    (m n : M) (v : X.I → R) :
    X.semilinear (m*n) v = X.semilinear m (X.semilinear n v) := by
  have e : σ m ∘ (X.A n *ᵥ (σ n ∘ v)) = (X.A n).map (σ m) *ᵥ (σ (m*n) ∘ v) := by
    rw [show σ (m*n) ∘ v = σ m ∘ (σ n ∘ v) from funext fun _ => h _ _ _]
    exact funext fun _ => RingHom.map_mulVec _ _ _ _
  rw [semilinear_apply, semilinear_apply, semilinear_apply, e, mulVec_mulVec, X.mul]

variable {X} {Y : System M R σ}

theorem comm_iff (B : Matrix Y.I X.I R) (m : M) :
    B * X.A m = Y.A m * B.map (σ m) ↔
      ∀ v, B *ᵥ X.semilinear m v = Y.semilinear m (B *ᵥ v) := by
  have e (v : X.I → R) : σ m ∘ (B *ᵥ v) = B.map (σ m) *ᵥ (σ m ∘ v) :=
    funext fun _ => RingHom.map_mulVec _ _ _ _
  simp only [semilinear_apply, e, mulVec_mulVec]
  refine ⟨fun h _ => by rw [h], fun h => Matrix.ext_of_mulVec_single fun i => ?_⟩
  have t : σ m ∘ Pi.single i (1 : R) = Pi.single i 1 := twist_basis _ _
  simpa only [t] using h (Pi.single i 1)

def linearIntertwiners (X Y : System M R σ) :
    (X ⟶ Y) ≃ {f : (X.I → R) →ₗ[R] (Y.I → R) //
      ∀ m v, f (X.semilinear m v) = Y.semilinear m (f v)} where
  toFun f := ⟨f.mat.mulVecLin, fun m => (comm_iff _ m).mp (f.comm m)⟩
  invFun f := ⟨f.val.toMatrix', fun m => (comm_iff _ m).mpr (by
    intro v
    simpa only [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix'] using f.property m v)⟩
  left_inv f := Hom.ext (Matrix.toMatrix'_mulVecLin _)
  right_inv f := Subtype.ext (LinearMap.mulVecLin_toMatrix' _)

end System

theorem arithmetic_action (X : ArithmeticFree) (m n : ℕ+) (v : X.I → MaxPlus ℤ) :
    X.semilinear (m*n) v = X.semilinear m (X.semilinear n v) :=
  X.semilinear_mul ArithmeticSite.frobenius_mul m n v

theorem scaling_action (X : ScalingFree) (m n : ℕ+) (v : X.I → Global) :
    X.semilinear (m*n) v = X.semilinear m (X.semilinear n v) := by
  apply X.semilinear_mul
  intro a b x
  apply Global.ext
  intro t
  rw [Global.ev_act, Global.ev_act, Global.ev_act, mul_comm, ScalingSite.dil_mul]

/-- The pointwise cocycle on the half-line. -/
theorem scaling_cocycle (X : ScalingFree) (m n : ℕ+) (t : ScalingSite.Ray) :
    (X.A (m*n)).map (Global.ev t) =
      (X.A m).map (Global.ev t) * (X.A n).map (Global.ev (ScalingSite.dil m t)) := by
  rw [X.mul, Matrix.map_mul]
  rfl

end ArithmeticTensor.FiniteFree
