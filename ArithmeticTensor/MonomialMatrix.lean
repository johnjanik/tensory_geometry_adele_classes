module

public import ArithmeticTensor.Tropical
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Monomial matrices over idempotent semirings (page 6)

The permutation takes a column to the row of its active entry. Weights
are indexed by output rows. The proof uses both matrix inverse equations,
and includes rank zero. It also works over the semiring of global sections
once its absence of zero divisors has been established.
-/

@[expose] public section

open Matrix Equiv
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.FiniteFree

class Idempotent (R : Type) [CommSemiring R] : Prop where
  add_self (x : R) : x + x = x

instance {G : Type} [AddCommMonoid G] [LinearOrder G] [IsOrderedAddMonoid G] :
    Idempotent (MaxPlus G) := ⟨MaxTropical.add_self⟩

variable {I J K R S : Type} [CommSemiring R] [CommSemiring S]

/-- A weighted permutation, with weights in the output coordinates. -/
def mono [DecidableEq I] (p : Perm I) (w : I → R) : Matrix I I R :=
  Matrix.of fun i j => if i = p j then w i else 0

section
variable [DecidableEq I]

theorem mono_apply (p : Perm I) (w : I → R) (i j : I) :
    mono p w i j = if i = p j then w i else 0 := rfl

@[simp] theorem mono_active (p : Perm I) (w : I → R) (i : I) :
    mono p w i (p⁻¹ i) = w i := by simp [mono_apply]

theorem mono_eq {p q : Perm I} {u v : I → R} (hu : ∀ i, u i ≠ 0)
    (e : mono p u = mono q v) : p = q ∧ u = v := by
  have h : p = q := by
    ext j
    by_contra hn
    have a := congrArg (fun A : Matrix I I R => A (p j) j) e
    exact hu _ (by simpa [mono_apply, hn] using a)
  subst q
  exact ⟨rfl, funext fun i => by rw [← mono_active p u i, e, mono_active]⟩

theorem mono_one (w : I → R) : mono 1 w = Matrix.diagonal w := by
  ext i j
  simp [mono_apply, diagonal_apply]
  split <;> simp_all

@[simp] theorem mono_id : mono (1 : Perm I) (fun _ => (1 : R)) = 1 := by
  rw [mono_one, diagonal_one]

theorem map_mono (h : R →+* S) (p : Perm I) (w : I → R) :
    (mono p w).map h = mono p (fun i => h (w i)) := by
  ext i j
  simp [mono_apply, apply_ite h]

variable [Fintype I]

theorem mono_mul (p : Perm I) (w : I → R) (B : Matrix I J R) (i : I) (j : J) :
    (mono p w * B) i j = w i * B (p⁻¹ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (p⁻¹ i) (Finset.mem_univ _), mono_active]
  intro k _ hn
  have h : i ≠ p k := fun he => hn (by rw [he]; simp)
  simp [mono_apply, h]

theorem mul_mono (B : Matrix J I R) (p : Perm I) (w : I → R) (i : J) (j : I) :
    (B * mono p w) i j = B i (p j) * w (p j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (p j) (Finset.mem_univ _)]
  · simp [mono_apply]
  · intro k _ hn
    simp [mono_apply, hn]

theorem mono_mul_mono (p q : Perm I) (w v : I → R) :
    mono p w * mono q v = mono (p * q) (fun i => w i * v (p⁻¹ i)) := by
  ext i j
  rw [mono_mul, mono_apply, mono_apply, Perm.mul_apply]
  have he : p⁻¹ i = q j ↔ i = p (q j) := p.symm_apply_eq
  simp only [he, mul_ite_zero]

def monoUnit (p : Perm I) (w : I → Rˣ) : (Matrix I I R)ˣ where
  val := mono p (fun i => w i)
  inv := mono p⁻¹ (fun i => ↑(w (p i))⁻¹)
  val_inv := by simp [mono_mul_mono]
  inv_val := by simp [mono_mul_mono]

theorem mono_isUnit (p : Perm I) (w : I → Rˣ) :
    IsUnit (mono p (fun i => (w i : R))) := ⟨monoUnit p w, rfl⟩

end

section Classification

variable [Idempotent R] [Nontrivial R] [NoZeroDivisors R]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Nontrivial R] [NoZeroDivisors R] [Fintype I] [DecidableEq I] in
theorem zero_term (A : Matrix I J R) (B : Matrix J I R) {i j : I}
    (h : (A * B) i j = 0) (k : J) : A i k * B k j = 0 := by
  let f := fun l => A i l * B l j
  have he : f k + ∑ l, f l = ∑ l, f l := by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ k), ← add_assoc, Idempotent.add_self]
  change ∑ l, f l = 0 at h
  rw [h, add_zero] at he
  exact he

/-- The diagonal forces a nonzero summand and the opposite equation
kills every other entry in the row. -/
theorem pivot (A : Matrix I J R) (B : Matrix J I R) (h : A * B = 1) (k : B * A = 1)
    (i : I) : ∃ j, A i j * B j i = 1 ∧ ∀ l, l ≠ j → A i l = 0 := by
  have diag : (A * B) i i = 1 := by rw [h, one_apply_eq]
  have hn := diag.trans_ne one_ne_zero
  rw [Matrix.mul_apply] at hn
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hz (l : J) (hl : l ≠ j) : A i l = 0 := by
    have hb : B j i ≠ 0 := right_ne_zero_of_mul hj
    exact (mul_eq_zero.mp (zero_term B A (i := j) (j := l)
      (by rw [k, one_apply_ne hl.symm]) i)).resolve_left hb
  refine ⟨j, ?_, hz⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun l _ hl => by rw [hz l hl, zero_mul])] at diag
  exact diag

/-- A rectangular pair of mutual inverses determines a bijection between
the two index sets and a unit in each row. -/
theorem inverse_shape (A : Matrix I J R) (B : Matrix J I R)
    (h : A * B = 1) (k : B * A = 1) :
    ∃ (p : J ≃ I) (w : I → Rˣ), ∀ i j, A i j = if i = p j then ↑(w i) else 0 := by
  choose u hu hz using pivot A B h k
  choose v hv hy using pivot B A k h
  have h₁ (j : J) : u (v j) = j := by
    by_contra e
    exact (right_ne_zero_of_mul ((hv j).trans_ne one_ne_zero)) (hz _ _ (Ne.symm e))
  have h₂ (i : I) : v (u i) = i := by
    by_contra e
    exact (right_ne_zero_of_mul ((hu i).trans_ne one_ne_zero)) (hy _ _ (Ne.symm e))
  refine ⟨⟨v, u, h₁, h₂⟩, fun i => Units.mkOfMulEqOne _ _ (hu i), ?_⟩
  intro i j
  change A i j = if i = v j then A i (u i) else 0
  split
  · next he => rw [he, h₁]
  · next he => exact hz _ _ (fun e => he (by rw [e, h₂]))

/-- Classification of invertible matrices, including uniqueness. -/
theorem isUnit_iff_monomial (A : Matrix I I R) :
    IsUnit A ↔ ∃! z : Perm I × (I → Rˣ), A = mono z.1 (fun i => ↑(z.2 i)) := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨p, w, e⟩ := inverse_shape a.val a.inv a.val_inv a.inv_val
    have he : a.val = mono p (fun i => ↑(w i)) := Matrix.ext e
    refine ⟨(p, w), he, ?_⟩
    rintro ⟨q, v⟩ hv
    obtain ⟨hp, hw⟩ := mono_eq (fun i => (v i).ne_zero) (hv.symm.trans he)
    exact Prod.ext hp (funext fun i => Units.ext (congrFun hw i))
  · rintro ⟨⟨p, w⟩, e, -⟩
    rw [e]
    exact mono_isUnit _ _

end Classification
end ArithmeticTensor.FiniteFree
