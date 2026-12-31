module

public import ArithmeticTensor.CrossedProduct

/-!
# The integrated form of a covariant pair

Evaluation at a coordinate of the universal product integrates the
pair on the completed algebra. The integrated form is the unique
star homomorphism with the required values on monomials.
-/

@[expose] public section

open scoped ZeroAtInfty ENNReal
noncomputable section
universe u v

namespace ArithmeticTensor.Crossed

variable (G : Type u) (X : Type v) [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

open scoped CStarAlgebra

variable {G X}

abbrev Rep (G : Type u) (X : Type v) (H : Type*) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :=
  Full G X →⋆ₙₐ[ℂ] (H →L[ℂ] H)

def Model.eval (P : Model G X) : Rep G X P.space where
  toFun a := val a P
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem eval_ext {a b : Full G X} (h : ∀ P : Model G X, P.eval a = P.eval b) : a = b :=
  val_injective (lp.ext (funext h))

/-- The norm is the supremum over covariant representations. -/
theorem universal_norm (a : Full G X) : ‖a‖ = ⨆ P : Model G X, ‖P.eval a‖ :=
  lp.norm_eq_ciSup (val a)

@[simp] theorem Model.eval_monomial (P : Model G X) (g : G) (f : C₀(X, ℂ)) :
    P.eval (monomial g f) = P.pair.term g f := rfl

theorem monomial_zero (g : G) : monomial g (0 : C₀(X, ℂ)) = 0 := by
  apply eval_ext
  intro P
  rw [Model.eval_monomial, Pair.term, map_zero, zero_mul, map_zero]

theorem monomial_add (g : G) (f h : C₀(X, ℂ)) :
    monomial g (f + h) = monomial g f + monomial g h := by
  apply eval_ext
  intro P
  rw [map_add, Model.eval_monomial, Model.eval_monomial, Model.eval_monomial]
  simp only [Pair.term, map_add, add_mul]

theorem monomial_smul (g : G) (c : ℂ) (f : C₀(X, ℂ)) :
    monomial g (c • f) = c • monomial g f := by
  apply eval_ext
  intro P
  rw [map_smul, Model.eval_monomial, Model.eval_monomial]
  simp only [Pair.term, map_smul, smul_mul_assoc]

/-- The canonical map of the coefficient algebra. -/
def coeff (G : Type u) [Group G] [MulAction G X] [ContinuousConstSMul G X] :
    C₀(X, ℂ) →⋆ₙₐ[ℂ] Full G X where
  toFun := monomial 1
  map_zero' := monomial_zero 1
  map_add' := monomial_add 1
  map_smul' := monomial_smul 1
  map_mul' f h := by rw [monomial_mul, one_mul, translate_one]
  map_star' f := by rw [monomial_star, inv_one, translate_one]

theorem coeff_apply (f : C₀(X, ℂ)) : coeff G f = monomial (1 : G) f := rfl

theorem coeff_mul (g : G) (f h : C₀(X, ℂ)) :
    coeff G f * monomial g h = monomial g (f * h) := by
  rw [coeff_apply, monomial_mul, one_mul, translate_one]

/-- Left translation preserves the star products that determine inner
products in every representation. -/
theorem shift_star_mul (k g l : G) (f h : C₀(X, ℂ)) :
    star (monomial (k * g) (translate k f)) * monomial (k * l) (translate k h) =
      star (monomial g f) * monomial l h := by
  apply eval_ext
  intro P
  simp only [map_mul, map_star, Model.eval_monomial, ← P.pair.shift_term, star_mul]
  rw [mul_assoc, ← mul_assoc (star (P.pair.op k)), ← P.pair.op_inv, P.pair.op_inv_mul, one_mul]

/-- Continuity here is automatic for star homomorphisms of C⋆-algebras. -/
theorem hom_ext {A : Type*} [NonUnitalCStarAlgebra A] {φ ψ : Full G X →⋆ₙₐ[ℂ] A}
    (h : ∀ g f, φ (monomial g f) = ψ (monomial g f)) : φ = ψ := by
  apply NonUnitalStarAlgHom.ext
  apply full_induction (isClosed_eq (map_continuous φ) (map_continuous ψ))
  · rw [map_zero, map_zero]
  · intro a b ha hb
    rw [map_add, map_add, ha, hb]
  · intro c a ha
    rw [map_smul, map_smul, ha]
  · exact h

namespace Pair

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : Pair G X H)

def model : Model G X where
  space := H
  pair := P

def integrated : Rep G X H := P.model.eval

@[simp] theorem integrated_monomial (g : G) (f : C₀(X, ℂ)) :
    P.integrated (monomial g f) = P.π f * P.op g := rfl

@[simp] theorem integrated_coeff (f : C₀(X, ℂ)) : P.integrated (coeff G f) = P.π f := by
  rw [coeff_apply, integrated_monomial, op_one, mul_one]

theorem integrated_unique :
    ∃! ρ : Rep G X H, ∀ g f, ρ (monomial g f) = P.π f * P.op g :=
  ⟨P.integrated, P.integrated_monomial, fun _ h => hom_ext h⟩

theorem integrated_sum {ι : Type*} (s : Finset ι) (g : ι → G) (f : ι → C₀(X, ℂ)) :
    P.integrated (∑ i ∈ s, monomial (g i) (f i)) = ∑ i ∈ s, P.π (f i) * P.op (g i) := by
  rw [map_sum]
  rfl

end Pair
end ArithmeticTensor.Crossed
