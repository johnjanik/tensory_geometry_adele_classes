module

public import ArithmeticTensor.FiniteTensor
public import ArithmeticTensor.ScalingGlobal

/-! # Symmetric monoidal equivalences for the two sites -/

@[expose] public section

open Matrix Equiv CategoryTheory
open scoped Kronecker MonoidalCategory
noncomputable section

namespace ArithmeticTensor.FiniteFree
namespace System

set_option backward.isDefEq.respectTransparency false

abbrev eye (R I : Type) [CommSemiring R] [DecidableEq I] := (1 : Matrix I I R)

section
variable {M N R S : Type} [Monoid M] [Monoid N] [CommSemiring R] [CommSemiring S]
  {σ : M → R →+* R} {τ : N → S →+* S}
  (u : N →* M) (r : R →+* S) (h : ∀ n a, r (σ (u n) a) = τ n (r a))

def changeCore : (change u r h).CoreMonoidal where
  εIso := reindex (Equiv.refl Unit) (fun _ i j => congrFun₂ (map_one_mat r).symm i j)
  μIso X Y := reindex (Equiv.refl (X.I × Y.I)) fun n i j =>
    congrFun₂ (map_kron (X.A (u n)) (Y.A (u n)) r).symm i j
  μIso_hom_natural_left {X Y} f Z := Hom.ext (by
    change (1 : Matrix (Y.I × Z.I) _ S) * (f.mat.map r ⊗ₖ (1 : Matrix Z.I Z.I S)) =
      (f.mat ⊗ₖ (1 : Matrix Z.I Z.I R)).map r * eye S (X.I × Z.I)
    unfold eye
    rw [Matrix.one_mul, Matrix.mul_one, map_kron, map_one_mat])
  μIso_hom_natural_right {X Y} Z f := Hom.ext (by
    change (1 : Matrix (Z.I × Y.I) _ S) * ((1 : Matrix Z.I Z.I S) ⊗ₖ f.mat.map r) =
      ((1 : Matrix Z.I Z.I R) ⊗ₖ f.mat).map r * eye S (Z.I × X.I)
    unfold eye
    rw [Matrix.one_mul, Matrix.mul_one, map_kron, map_one_mat])
  associativity X Y Z := Hom.ext (by
    let e := prodAssoc X.I Y.I Z.I
    change (lin (R := R) e).map r * eye S ((X.I × Y.I) × Z.I) * ((1 : Matrix (X.I × Y.I) _ S) ⊗ₖ
        (1 : Matrix Z.I Z.I S)) =
      eye S (X.I × (Y.I × Z.I)) * ((1 : Matrix X.I X.I S) ⊗ₖ (1 : Matrix (Y.I × Z.I) _ S)) * lin (R := S) e
    unfold eye
    rw [map_lin, one_kronecker_one, one_kronecker_one, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul])
  left_unitality X := Hom.ext (by
    change lin (R := S) (punitProd X.I) = (lin (R := R) (punitProd X.I)).map r * eye S (Unit × X.I) *
      ((1 : Matrix Unit Unit S) ⊗ₖ (1 : Matrix X.I X.I S))
    unfold eye
    rw [map_lin, one_kronecker_one, Matrix.mul_one, Matrix.mul_one])
  right_unitality X := Hom.ext (by
    change lin (R := S) (prodPUnit X.I) = (lin (R := R) (prodPUnit X.I)).map r * eye S (X.I × Unit) *
      ((1 : Matrix X.I X.I S) ⊗ₖ (1 : Matrix Unit Unit S))
    unfold eye
    rw [map_lin, one_kronecker_one, Matrix.mul_one, Matrix.mul_one])

instance : (change u r h).Monoidal := (changeCore u r h).toMonoidal

instance : (change u r h).Braided where
  braided X Y := Hom.ext (by
    change (lin (R := R) (prodComm X.I Y.I)).map r * eye S (X.I × Y.I) =
      eye S (Y.I × X.I) * lin (R := S) (prodComm X.I Y.I)
    unfold eye
    rw [Matrix.mul_one, Matrix.one_mul, map_lin])

end

variable {S : Type} [CommSemiring S]

theorem rational_tensor (X Y : Rep ℕ+ S) (d : D) :
    (tensor X Y).rational d = X.rational d ⊗ₖ Y.rational d := by
  obtain ⟨m,n,h⟩ := fraction d
  apply ((tensor X Y).unit n).mul_right_cancel
  rw [clear_den _ h]
  change X.A m ⊗ₖ Y.A m = (X.rational d ⊗ₖ Y.rational d) * (X.A n ⊗ₖ Y.A n)
  rw [← mul_kronecker_mul, X.clear_den h, Y.clear_den h]

theorem rational_trivial (d : D) :
    (trivial (fun _ : ℕ+ => RingHom.id S)).rational d = 1 := by
  obtain ⟨m,n,h⟩ := fraction d
  have e := clear_den (trivial (fun _ => RingHom.id S)) h
  change _ * 1 = 1 at e
  rwa [mul_one] at e

def extendCore : (extend (S := S)).CoreMonoidal where
  εIso := reindex (Equiv.refl Unit) fun d i j => congrFun₂ (rational_trivial (S := S) d).symm i j
  μIso X Y := reindex (Equiv.refl (X.I × Y.I)) fun d i j => congrFun₂ (rational_tensor X Y d).symm i j
  μIso_hom_natural_left {X Y} f Z := Hom.ext (by
    change (1 : Matrix (Y.I × Z.I) _ S) * (f.mat ⊗ₖ (1 : Matrix Z.I Z.I S)) =
      (f.mat ⊗ₖ (1 : Matrix Z.I Z.I S)) * eye S (X.I × Z.I)
    unfold eye
    rw [Matrix.one_mul, Matrix.mul_one])
  μIso_hom_natural_right {X Y} Z f := Hom.ext (by
    change (1 : Matrix (Z.I × Y.I) _ S) * ((1 : Matrix Z.I Z.I S) ⊗ₖ f.mat) =
      ((1 : Matrix Z.I Z.I S) ⊗ₖ f.mat) * eye S (Z.I × X.I)
    unfold eye
    rw [Matrix.one_mul, Matrix.mul_one])
  associativity X Y Z := Hom.ext (by
    let e := prodAssoc X.I Y.I Z.I
    change lin (R := S) e * eye S ((X.I × Y.I) × Z.I) * ((1 : Matrix (X.I × Y.I) _ S) ⊗ₖ (1 : Matrix Z.I Z.I S)) =
      eye S (X.I × (Y.I × Z.I)) * ((1 : Matrix X.I X.I S) ⊗ₖ (1 : Matrix (Y.I × Z.I) _ S)) * lin (R := S) e
    unfold eye
    rw [one_kronecker_one, one_kronecker_one, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul, Matrix.one_mul])
  left_unitality X := Hom.ext (by
    change lin (R := S) (punitProd X.I) = lin (R := S) (punitProd X.I) * eye S (Unit × X.I) *
      ((1 : Matrix Unit Unit S) ⊗ₖ (1 : Matrix X.I X.I S))
    unfold eye
    rw [one_kronecker_one, Matrix.mul_one, Matrix.mul_one])
  right_unitality X := Hom.ext (by
    change lin (R := S) (prodPUnit X.I) = lin (R := S) (prodPUnit X.I) * eye S (X.I × Unit) *
      ((1 : Matrix X.I X.I S) ⊗ₖ (1 : Matrix Unit Unit S))
    unfold eye
    rw [one_kronecker_one, Matrix.mul_one, Matrix.mul_one])

instance : (extend (S := S)).Monoidal := extendCore.toMonoidal

instance : (extend (S := S)).Braided where
  braided X Y := Hom.ext (by
    change lin (R := S) (prodComm X.I Y.I) * eye S (X.I × Y.I) = eye S (Y.I × X.I) * lin (R := S) (prodComm X.I Y.I)
    unfold eye
    rw [Matrix.mul_one, Matrix.one_mul])

end System

namespace Split

variable {R S : Type} [CommSemiring R] [CommSemiring S] {σ : ℕ+ → R →+* R}
    [Nontrivial R] [NoZeroDivisors R] [Idempotent R]
    [Nontrivial S] [NoZeroDivisors S] [Idempotent S] (d : Split R S σ)

instance : d.reduceFunctor.Braided := by unfold reduceFunctor; infer_instance
instance : d.constants.Braided := by unfold constants; infer_instance
instance : d.equivalence.functor.Braided :=
  inferInstanceAs (d.reduceFunctor ⋙ System.extend).Braided

end Split

instance arithmeticBraided : arithmeticEquivalence.functor.Braided :=
  inferInstanceAs arithmetic.equivalence.functor.Braided

instance scalingBraided : scalingEquivalence.functor.Braided :=
  inferInstanceAs scaling.equivalence.functor.Braided

end ArithmeticTensor.FiniteFree
