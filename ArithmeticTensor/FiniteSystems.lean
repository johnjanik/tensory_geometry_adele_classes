module

public import ArithmeticTensor.MonomialMatrix
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Based finite free systems (page 6)

An invertible *linearization* is an invertible matrix. The semilinear
operator itself need not be bijective. All rectangular intertwiners are
allowed, also between different ranks.
-/

@[expose] public section

open CategoryTheory Matrix Equiv
open scoped Kronecker
noncomputable section

namespace ArithmeticTensor.FiniteFree

structure System (M R : Type) [Monoid M] [CommSemiring R] (σ : M → R →+* R) where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  A : M → Matrix I I R
  unit (n : M) : IsUnit (A n)
  one : A 1 = 1
  mul (m n : M) : A (m * n) = A m * (A n).map (σ m)

attribute [instance] System.fin System.dec

abbrev Rep (M R : Type) [Monoid M] [CommSemiring R] :=
  System M R (fun _ => RingHom.id R)

namespace System

variable {M N R S : Type} [Monoid M] [Monoid N] [CommSemiring R] [CommSemiring S]
  {σ : M → R →+* R} {τ : N → S →+* S}

@[ext] structure Hom (X Y : System M R σ) where
  mat : Matrix Y.I X.I R
  comm (m : M) : mat * X.A m = Y.A m * mat.map (σ m)

theorem map_one_mat {I : Type} [DecidableEq I] (f : R →+* S) :
    (1 : Matrix I I R).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)

instance : Category (System M R σ) where
  Hom := Hom
  id X := ⟨1, fun _ => by rw [map_one_mat, Matrix.one_mul, Matrix.mul_one]⟩
  comp f g := ⟨g.mat * f.mat, fun m => by
    rw [Matrix.mul_assoc, f.comm m, ← Matrix.mul_assoc, g.comm m, Matrix.mul_assoc,
      Matrix.map_mul]⟩
  id_comp _ := Hom.ext (Matrix.mul_one _)
  comp_id _ := Hom.ext (Matrix.one_mul _)
  assoc _ _ _ := Hom.ext (Matrix.mul_assoc _ _ _).symm

variable {X Y Z : System M R σ}

@[simp] theorem id_mat (X : System M R σ) : (𝟙 X : Hom X X).mat = 1 := rfl

@[simp] theorem comp_mat (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : Hom X Z).mat = g.mat * f.mat := rfl

/-- Reindex the action and apply an equivariant map to all coefficients. -/
def change (u : N →* M) (r : R →+* S)
    (h : ∀ n a, r (σ (u n) a) = τ n (r a)) :
    System M R σ ⥤ System N S τ where
  obj X := {
    I := X.I
    A n := (X.A (u n)).map r
    unit n := (X.unit (u n)).map r.mapMatrix
    one := by rw [map_one, X.one, map_one_mat]
    mul m n := by
      rw [map_mul, X.mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
      exact congrArg _ (congrArg _ (funext (h m))) }
  map {X Y} f := ⟨f.mat.map r, fun n => by
    change f.mat.map r * (X.A (u n)).map r = (Y.A (u n)).map r * (f.mat.map r).map _
    rw [← Matrix.map_mul, f.comm, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
    exact congrArg _ (congrArg _ (funext (h n)))⟩
  map_id _ := Hom.ext (map_one_mat r)
  map_comp _ _ := Hom.ext Matrix.map_mul

/-- Turn an intertwiner into an isomorphism using only its underlying inverse. -/
def isoOfInv (f : X ⟶ Y) (B : Matrix X.I Y.I R)
    (l : B * f.mat = 1) (r : f.mat * B = 1) : X ≅ Y where
  hom := f
  inv := ⟨B, fun m => by
    have eq : f.mat.map (σ m) * B.map (σ m) = 1 := by
      rw [← Matrix.map_mul, r, map_one_mat]
    calc
      _ = B * Y.A m * (f.mat.map (σ m) * B.map (σ m)) := by rw [eq, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, Matrix.mul_assoc B, ← f.comm,
        ← Matrix.mul_assoc B, l, Matrix.one_mul]⟩
  hom_inv_id := Hom.ext l
  inv_hom_id := Hom.ext r

theorem map_kron {I J K L : Type} (A : Matrix I J R) (B : Matrix K L R) (r : R →+* S) :
    (A ⊗ₖ B).map r = A.map r ⊗ₖ B.map r := by
  ext ⟨_,_⟩ ⟨_,_⟩
  exact map_mul r _ _

def tensor (X Y : System M R σ) : System M R σ where
  I := X.I × Y.I
  A n := X.A n ⊗ₖ Y.A n
  unit n := by
    obtain ⟨a, ha⟩ := X.unit n
    obtain ⟨b, hb⟩ := Y.unit n
    rw [← ha, ← hb]
    exact ⟨⟨a.val ⊗ₖ b.val, a.inv ⊗ₖ b.inv, by rw [← mul_kronecker_mul, a.val_inv, b.val_inv,
      one_kronecker_one], by rw [← mul_kronecker_mul, a.inv_val, b.inv_val,
      one_kronecker_one]⟩, rfl⟩
  one := by rw [X.one, Y.one, one_kronecker_one]
  mul m n := by rw [X.mul, Y.mul, map_kron, mul_kronecker_mul]

def tensorHom {W : System M R σ} (f : X ⟶ Y) (g : Z ⟶ W) :
    tensor X Z ⟶ tensor Y W :=
  ⟨f.mat ⊗ₖ g.mat, fun n => by
    change (f.mat ⊗ₖ g.mat) * (X.A n ⊗ₖ Z.A n) =
      (Y.A n ⊗ₖ W.A n) * (f.mat ⊗ₖ g.mat).map (σ n)
    rw [← mul_kronecker_mul, f.comm, g.comm, map_kron, mul_kronecker_mul]⟩

def trivial (σ : M → R →+* R) : System M R σ where
  I := Unit
  A _ := 1
  unit _ := isUnit_one
  one := rfl
  mul _ _ := by rw [map_one_mat, one_mul]

section
variable [Idempotent R] [Nontrivial R] [NoZeroDivisors R] (X : System M R σ)

def coords (n : M) : Perm X.I × (X.I → Rˣ) :=
  ((isUnit_iff_monomial _).mp (X.unit n)).exists.choose

theorem shape (n : M) : X.A n = mono (X.coords n).1 (fun i => ↑((X.coords n).2 i)) :=
  ((isUnit_iff_monomial _).mp (X.unit n)).exists.choose_spec

theorem coords_mul (m n : M) :
    (X.coords (m*n)).1 = (X.coords m).1 * (X.coords n).1 ∧
    (fun i => ((X.coords (m*n)).2 i : R)) =
      fun i => ↑((X.coords m).2 i) * σ m ((X.coords n).2 ((X.coords m).1⁻¹ i)) := by
  apply mono_eq (fun i => ((X.coords (m*n)).2 i).ne_zero)
  rw [← X.shape, X.mul, X.shape m, X.shape n, map_mono, mono_mul_mono]

def perm : M →* Perm X.I where
  toFun n := (X.coords n).1
  map_one' := by
    have e := (X.shape 1).symm.trans (X.one.trans mono_id.symm)
    exact (mono_eq (fun i => ((X.coords 1).2 i).ne_zero) e).1
  map_mul' m n := (X.coords_mul m n).1

def wt (n : M) : X.I → Rˣ := (X.coords n).2

theorem decompose (n : M) : X.A n = mono (X.perm n) (fun i => ↑(X.wt n i)) :=
  X.shape n

theorem wt_mul (m n : M) (i : X.I) :
    (X.wt (m*n) i : R) = ↑(X.wt m i) * σ m (X.wt n ((X.perm m)⁻¹ i)) :=
  congrFun (X.coords_mul m n).2 i

end
end System
end ArithmeticTensor.FiniteFree
