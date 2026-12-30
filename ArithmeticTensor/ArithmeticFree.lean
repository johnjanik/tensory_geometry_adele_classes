module

public import ArithmeticTensor.RationalActions
public import ArithmeticTensor.ArithmeticScalars

/-! # Boolean reduction of finite free arithmetic objects -/

@[expose] public section

open CategoryTheory MaxTropical
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.FiniteFree
open ArithmeticSite

section
variable {G : Type}

def valT (a : G) : MaxPlus G := trop (a : WithBot G)

@[simp] theorem valT_zero [AddCommGroup G] : valT (0 : G) = 1 := rfl

theorem valT_add [AddCommGroup G] (a b : G) : valT (a+b) = valT a * valT b := by
  rw [valT, valT, valT, WithBot.coe_add, trop_add]

theorem valT_injective : Function.Injective (valT (G := G)) :=
  fun _ _ h => WithBot.coe_injective (trop_injective h)

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

def unitT (a : G) : (MaxPlus G)ˣ where
  val := valT a
  inv := valT (-a)
  val_inv := by rw [← valT_add, add_neg_cancel, valT_zero]
  inv_val := by rw [← valT_add, neg_add_cancel, valT_zero]

theorem unit_finite (x : (MaxPlus G)ˣ) : ∃ a, (x : MaxPlus G) = valT a :=
  (maxCases x.val).resolve_left x.ne_zero

def logT (x : (MaxPlus G)ˣ) := (unit_finite x).choose

@[simp] theorem valT_logT (x : (MaxPlus G)ˣ) : valT (logT x) = x :=
  (unit_finite x).choose_spec.symm

theorem logT_mul (x y : (MaxPlus G)ˣ) : logT (x*y) = logT x + logT y := by
  apply valT_injective
  rw [valT_add, valT_logT, valT_logT, valT_logT, Units.val_mul]

end

/-- The max-plus extension of the trivial ordered group is the Boolean semifield. -/
abbrev TrivialGroup := ↥(⊥ : AddSubgroup ℤ)
abbrev Boolean := MaxPlus TrivialGroup

theorem bool_cases (x : Boolean) : x = 0 ∨ x = 1 := by
  rcases maxCases x with h | ⟨a, rfl⟩
  · exact Or.inl h
  · rw [Subsingleton.elim a 0]
    exact Or.inr rfl

@[simp] theorem bool_unit (x : Booleanˣ) : (x : Boolean) = 1 :=
  (bool_cases _).resolve_left x.ne_zero

def booleanReduction : MaxPlus ℤ →+* Boolean := maxMap 0 (fun _ _ _ => le_rfl)
def booleanLift : Boolean →+* MaxPlus ℤ := maxMap 0 (fun _ _ _ => le_rfl)
def booleanTropical : Boolean →+* TropicalReal := maxMap 0 (fun _ _ _ => le_rfl)

theorem bool_intertwiner (n : ℕ+) (hn : 1 < (n : ℕ)) (x : MaxPlus ℤ) (u v : Booleanˣ)
    (h : x * booleanLift u = booleanLift v * frobenius n x) :
    x = booleanLift (booleanReduction x) := by
  rw [bool_unit, bool_unit, map_one, mul_one, one_mul] at h
  rcases maxCases x with rfl | ⟨a, rfl⟩
  · simp
  rw [frobenius_finite] at h
  have e := WithBot.coe_injective (trop_injective h)
  have ha : a = 0 := by
    apply Int.eq_of_mul_eq_mul_left (show ((n : ℕ) : ℤ) - 1 ≠ 0 by omega)
    rw [sub_mul, one_mul, ← e, sub_self, mul_zero]
  subst a
  rfl

def arithmetic : Split (MaxPlus ℤ) Boolean frobenius where
  red := booleanReduction
  lift := booleanLift
  retract a := by rcases bool_cases a with rfl | rfl <;> simp
  reduce n x := by
    rcases maxCases x with rfl | ⟨a,rfl⟩
    · simp
    · rfl
  fixed n a := by rcases bool_cases a with rfl | rfl <;> simp
  shift := valT
  zero := rfl
  add := valT_add
  scale := frobenius_finite
  residue _ := rfl
  factor x := by
    obtain ⟨a,h⟩ := unit_finite x
    rw [h, show booleanReduction (valT a) = 1 from rfl, map_one]
    simp only [one_mul]
    exact ⟨a, rfl, fun _ e => (valT_injective e).symm⟩
  rigid := bool_intertwiner

abbrev ArithmeticFree := System ℕ+ (MaxPlus ℤ) frobenius

def arithmeticEquivalence : ArithmeticFree ≌ Rep D Boolean := arithmetic.equivalence

theorem permutation_action {M : Type} [Monoid M] (X : Rep M Boolean) (n : M) :
    X.A n = mono (X.perm n) (fun _ => 1) := by
  rw [X.decompose]
  simp only [bool_unit]

end ArithmeticTensor.FiniteFree
