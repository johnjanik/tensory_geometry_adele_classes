module

public import ArithmeticTensor.ArithmeticCone
public import ArithmeticTensor.IntegralWeights

/-!
# From the dilation monoid to the positive rational group

Extension is characterized by clearing one denominator. This works
for a noncommutative target and is functorial for every intertwiner.
-/

@[expose] public section

open CategoryTheory Matrix
noncomputable section

namespace ArithmeticTensor.FiniteFree
open ArithmeticSite

def positiveUnits : Subgroup ℚˣ where
  carrier := {u : ℚˣ | (0 : ℚ) < u.val}
  one_mem' := by change (0 : ℚ) < 1; exact one_pos
  mul_mem' {a b} ha hb := by
    change 0 < a.val * b.val
    exact mul_pos ha hb
  inv_mem' {u} hu := by
    change 0 < ((u⁻¹ : ℚˣ) : ℚ)
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr hu

abbrev D := ↥positiveUnits

def incl : ℕ+ →* D where
  toFun n := ⟨Units.mk0 (weight n) (weight_ne n), by change 0 < weight n; exact weight_pos n⟩
  map_one' := Subtype.ext (Units.ext weight_one)
  map_mul' m n := Subtype.ext (Units.ext (weight_mul m n))

theorem incl_injective : Function.Injective incl :=
  fun _ _ h => weight_injective (congrArg (fun x : D => (x.val : ℚ)) h)

theorem fraction (d : D) : ∃ m n : ℕ+, d * incl n = incl m := by
  let r : ℚ := d.val
  obtain ⟨m, h⟩ := weight_of_pos (Rat.num_pos.mpr (show 0 < r by exact d.property))
  refine ⟨m, ⟨r.den, r.den_pos⟩, Subtype.ext (Units.ext ?_)⟩
  change r * (r.den : ℚ) = weight m
  rw [h, ← eq_div_iff (Nat.cast_ne_zero.mpr r.den_pos.ne'), Rat.num_div_den]

namespace System
variable {S : Type} [CommSemiring S]

theorem act_mul {M : Type} [Monoid M] (X : Rep M S) (m n : M) :
    X.A (m*n) = X.A m * X.A n := X.mul m n

variable (X : Rep ℕ+ S)

theorem clear_exists (d : D) :
    ∃ B : (Matrix X.I X.I S)ˣ, ∀ m n, d * incl n = incl m → B.val * X.A n = X.A m := by
  obtain ⟨a,b,h⟩ := fraction d
  refine ⟨(X.unit a).unit * (X.unit b).unit⁻¹, fun m n e => ?_⟩
  have eq : n*b = b*n := mul_comm _ _
  have k : a*n = m*b := incl_injective (by
    rw [map_mul, map_mul, ← h, ← e, mul_assoc, mul_assoc, mul_comm (incl b)])
  apply (X.unit b).mul_right_cancel
  have hi : (X.unit b).unit.inv * X.A b = (1 : Matrix X.I X.I S) := (X.unit b).unit.inv_val
  rw [mul_assoc, ← act_mul, eq, act_mul, ← mul_assoc, Units.val_mul, mul_assoc (↑(X.unit a).unit : Matrix X.I X.I S),
    show (↑((X.unit b).unit⁻¹) : Matrix X.I X.I S) * X.A b = 1 from hi, mul_one, (X.unit a).unit_spec, ← act_mul, k, act_mul]

def rational (d : D) := (X.clear_exists d).choose.val

theorem clear_den {d : D} {m n : ℕ+} (e : d * incl n = incl m) :
    X.rational d * X.A n = X.A m := (X.clear_exists d).choose_spec m n e

@[simp] theorem rational_incl (n : ℕ+) : X.rational (incl n) = X.A n := by
  have h := X.clear_den (show incl n * incl 1 = incl n by simp)
  rwa [X.one, mul_one] at h

theorem rational_mul (d e : D) : X.rational (d*e) = X.rational d * X.rational e := by
  obtain ⟨m,n,h⟩ := fraction d
  obtain ⟨a,b,k⟩ := fraction e
  apply (X.unit (b*n)).mul_right_cancel
  have he : d*e*incl (b*n) = incl (m*a) := by
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc e, k, mul_comm (incl a), ← mul_assoc, h]
  rw [X.clear_den he, act_mul, act_mul, mul_assoc, ← mul_assoc (X.rational e),
    X.clear_den k, ← act_mul X a n, mul_comm a, act_mul, ← mul_assoc, X.clear_den h]

def extended : Rep D S where
  I := X.I
  A := X.rational
  one := by rw [← map_one incl, rational_incl, X.one]
  mul := X.rational_mul
  unit d := (X.clear_exists d).choose.isUnit

theorem rational_unique (B : D → Matrix X.I X.I S)
    (mul : ∀ d e, B (d*e) = B d * B e) (inc : ∀ n, B (incl n) = X.A n) :
    B = X.rational := by
  funext d
  obtain ⟨m,n,h⟩ := fraction d
  apply (X.unit n).mul_right_cancel
  rw [X.clear_den h, ← inc n, ← mul, h, inc]

theorem cancel {I J : Type} [DecidableEq I] [Fintype I] {A : Matrix I I S}
    (u : IsUnit A) {B C : Matrix J I S} (h : B * A = C * A) : B = C := by
  obtain ⟨a,rfl⟩ := u
  have e := congrArg (fun M : Matrix J I S => M * a.inv) h
  simpa only [Matrix.mul_assoc, a.val_inv, Matrix.mul_one] using e

theorem rational_comm {X Y : Rep ℕ+ S} (f : X ⟶ Y) (d : D) :
    f.mat * X.rational d = Y.rational d * f.mat := by
  obtain ⟨m,n,h⟩ := fraction d
  have c (l) : f.mat * X.A l = Y.A l * f.mat := f.comm l
  apply cancel (X.unit n)
  rw [Matrix.mul_assoc, X.clear_den h, Matrix.mul_assoc, c n, ← Matrix.mul_assoc,
    Y.clear_den h, c m]

def extend : Rep ℕ+ S ⥤ Rep D S where
  obj X := X.extended
  map f := ⟨f.mat, rational_comm f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def restrict : Rep D S ⥤ Rep ℕ+ S :=
  change incl (RingHom.id S) (fun _ _ => rfl)

theorem extend_restrict (Y : Rep D S) :
    (restrict.obj Y).rational = Y.A :=
  (rational_unique _ _ (act_mul Y) (fun _ => rfl)).symm

instance extend_equivalence : (extend (S := S)).IsEquivalence where
  faithful := ⟨fun {X Y _ _} h => Hom.ext (congrArg (fun f : extend.obj X ⟶ extend.obj Y => f.mat) h)⟩
  full := ⟨fun {X Y} f => by
    let B : Matrix Y.I X.I S := f.mat
    have c (n) : B * X.A n = Y.A n * B := by
      have h : B * X.rational (incl n) = Y.rational (incl n) * B := f.comm (incl n)
      rwa [rational_incl, rational_incl] at h
    exact ⟨⟨B, c⟩, rfl⟩⟩
  essSurj := ⟨fun Y => by
    refine ⟨restrict.obj Y, ⟨isoOfInv (X := extend.obj (restrict.obj Y)) (Y := Y)
      ⟨(1 : Matrix Y.I Y.I S), ?_⟩ (1 : Matrix Y.I Y.I S) (one_mul _) (one_mul _)⟩⟩
    intro d
    have h : (extend.obj (restrict.obj Y)).A d = Y.A d := congrFun (extend_restrict Y) d
    exact (Matrix.one_mul _).trans (h.trans (Matrix.mul_one _).symm)⟩

end System

namespace Split
variable {R S : Type} [CommSemiring R] [CommSemiring S] {σ : ℕ+ → R →+* R}
    [Nontrivial R] [NoZeroDivisors R] [Idempotent R]
    [Nontrivial S] [NoZeroDivisors S] [Idempotent S]

def equivalence (d : Split R S σ) : System ℕ+ R σ ≌ Rep D S :=
  (d.reduceFunctor ⋙ System.extend).asEquivalence

end Split
end ArithmeticTensor.FiniteFree
