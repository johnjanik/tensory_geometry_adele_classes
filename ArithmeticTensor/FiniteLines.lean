module

public import ArithmeticTensor.FiniteDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Rank one and the ordinary rational action (page 7) -/

@[expose] public section

open CategoryTheory Matrix Equiv ProfiniteGrp
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.FiniteFree

/-- In rank one the integral cocycle has the form (1−n)b. -/
theorem rank_one_exponent (X : ArithmeticFree) [Subsingleton X.I] (i : X.I) :
    ∃ b : ℤ, ∀ n : ℕ+, arithmetic.slope (X.wt n i) = (1 - (n : ℕ)) * b := by
  refine ⟨arithmetic.basis X i, fun n => ?_⟩
  rw [arithmetic.basis_spec, Subsingleton.elim ((X.perm n)⁻¹ i) i, sub_mul, one_mul]

def arithmeticLineIso (X : ArithmeticFree) [Unique X.I] : X ≅ System.trivial ArithmeticSite.frobenius :=
  (arithmetic.gauge X).symm ≪≫
    System.reindex (Equiv.ofUnique X.I Unit) (fun n i j => by
      let Y := arithmetic.reduceFunctor.obj X
      have e : Y.A n = 1 := by
        rw [permutation_action, show Y.perm n = 1 from Equiv.ext fun _ =>
          (show ∀ i j : X.I, i = j from fun _ _ => Subsingleton.elim _ _) _ _, mono_id]
      change arithmetic.lift (Y.A n i j) = (1 : Matrix Unit Unit (MaxPlus ℤ)) _ _
      rw [e]
      have he : i = j := Subsingleton.elim (α := X.I) _ _
      subst j
      exact (congrArg arithmetic.lift (Matrix.one_apply_eq (α := Boolean) (i := (i : Y.I)))).trans
        (map_one _))

/-- A character line as a globally free rank-one Scaling Site object. -/
abbrev characterLine (w : W ℝ) := scaling.model (Weighted.line w)

theorem characterLine_iso_iff (w v : W ℝ) :
    Nonempty (characterLine w ≅ characterLine v) ↔ w = v := by
  constructor
  · rintro ⟨e⟩
    let C := Weighted.line w
    let E := Weighted.line v
    let f := scaling.realize.preimageIso (X := C.rep) (Y := E.rep) e
    have h : C.Intertwines E f.hom.mat := f.hom.comm
    have hn : f.hom.mat () () ≠ 0 := by
      intro hz
      have he : f.hom.mat = 0 := Matrix.ext fun _ _ => hz
      have hi : f.inv.mat * f.hom.mat = (1 : Matrix C.rep.I C.rep.I TropicalReal) := congrArg System.Hom.mat f.hom_inv_id
      rw [he, Matrix.mul_zero] at hi
      have a := congrFun₂ hi () ()
      exact zero_ne_one (α := TropicalReal) a
    exact Weighted.same_weight h hn
  · rintro rfl
    exact ⟨Iso.refl _⟩

def logWeight (β : ℝ) : W ℝ :=
  AddMonoidHom.mk' (fun x => β * Real.log (x.toMul.val.val : ℝ)) fun x y => by
    have h (d : D) : (d.val.val : ℝ) ≠ 0 :=
      Rat.cast_ne_zero.mpr d.val.ne_zero
    simp only [toMul_add, Subgroup.coe_mul, Units.val_mul, Rat.cast_mul, Real.log_mul (h _) (h _),
      mul_add]

theorem logWeight_incl (β : ℝ) (n : ℕ+) :
    logWeight β (.ofMul (incl n)) = β * Real.log (n : ℕ) := by
  change β * Real.log (((n : ℕ) : ℚ) : ℝ) = _
  rw [Rat.cast_natCast]

theorem logWeight_injective : Function.Injective logWeight := by
  intro a b h
  have e := DFunLike.congr_fun h (Additive.ofMul (incl 2))
  rw [logWeight_incl, logWeight_incl] at e
  have hn : 1 < (((2 : ℕ+) : ℕ) : ℝ) := Nat.one_lt_cast.mpr (by decide)
  exact mul_right_cancel₀ (Real.log_pos hn).ne' e

theorem logLine_iso_iff (a b : ℝ) :
    Nonempty (characterLine (logWeight a) ≅ characterLine (logWeight b)) ↔ a = b := by
  rw [characterLine_iso_iff, logWeight_injective.eq_iff]

theorem logLine_matrix (β : ℝ) (n : ℕ+) (t : ScalingSite.Ray) :
    Global.ev t ((characterLine (logWeight β)).A n () ()) =
      valT (β * Real.log (n : ℕ)) := by
  change (Weighted.line (logWeight β)).matrix (incl n) () () = _
  rw [Weighted.act, mono_apply]
  exact congrArg valT (logWeight_incl β n)

def evalCharacter (d : D) : W ℝ →+ ℝ :=
  AddMonoidHom.mk' (fun w => w (.ofMul d)) fun _ _ => rfl

/-- The abstract dual contains the ordinary rational action, with
translation on character lines given by evaluation. -/
def rationalPoint : D →* Params ℝ where
  toFun d := (ProfiniteCompletion.etaFn (GrpCat.of D) d, .ofAdd (evalCharacter d))
  map_one' := Prod.ext rfl (Multiplicative.toAdd.injective (AddMonoidHom.ext fun w => map_zero w))
  map_mul' d e := Prod.ext rfl (Multiplicative.toAdd.injective
    (AddMonoidHom.ext fun w => map_add w (.ofMul d) (.ofMul e)))

theorem rationalPoint_action (d : D) (C : Weighted ℝ) :
    (scaling.component (RingHom.id TropicalReal) (scalingDual.symm (rationalPoint d))
      (scaling.model C)).val = C.matrix d := by
  have h := scaling.lift_component (RingHom.id TropicalReal) (rationalPoint d) C
  exact (congrArg Units.val h).trans rfl

end ArithmeticTensor.FiniteFree
