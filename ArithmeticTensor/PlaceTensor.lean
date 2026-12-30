module

public import ArithmeticTensor.PlaceValue
public import ArithmeticTensor.CharacterLine
public import ArithmeticTensor.MarkedTensor

/-!
# The single-place tensor and its local stabilizer

This is the tensor in the full category of equivariant sheaves on the
adèles. The two cases for the stabilizer are proved inside the entire
linear automorphism group of its evaluated fiber.
-/

@[expose] public section

open CategoryTheory NumberField
open scoped ArithmeticTensor NumberField.AdeleRing TensorProduct
noncomputable section
universe u

namespace ArithmeticTensor.Place

open ESheaf FiniteFree

variable {K : Type u} [Field K] [NumberField K] (v : Place K)

abbrev line : AdeleSheaf K := CharacterLine.line v.character 𝔸[K]

/-- The equivariant section as a global tensor. -/
def tensor : unit (adeleScalars K) ⟶ v.line :=
  CharacterLine.tensor v.character v.value v.continuous_value v.equivariant

abbrev coordinate (a : 𝔸[K]) : v.line.fiber a ≃ₗ[TropicalReal] TropicalReal :=
  CharacterLine.coordinate v.character a

theorem tensor_value (a : 𝔸[K]) : v.coordinate a (marked v.tensor a) = v.value a :=
  CharacterLine.coordinate_tensor v.character v.value v.continuous_value a v.equivariant

theorem tensor_zero_iff (a : 𝔸[K]) : marked v.tensor a = 0 ↔ v.coord a = 0 := by
  rw [← (v.coordinate a).injective.eq_iff, map_zero, tensor_value, value_zero_iff]

theorem tensor_log {a : 𝔸[K]} (h : v.coord a ≠ 0) :
    v.coordinate a (marked v.tensor a) = valT (Real.log ‖v.coord a‖) := by
  rw [tensor_value, value_log _ h]

/-- In the chosen frame the action adds the ordinary logarithm of |k| at v. -/
theorem transport {a b : 𝔸[K]} (k : Kˣ) (p : k • a = b) (z : v.line.fiber a) :
    v.coordinate b (v.line.transport k p z) =
      valT (Real.log (v.absolute k.val)) * v.coordinate a z := by
  rw [← character_log]
  exact CharacterLine.coordinate_transport v.character k p z

abbrev stabilizer (a : 𝔸[K]) : Subgroup (ArithmeticTensor.GL TropicalReal (v.line.fiber a)) :=
  GL.fixing TropicalReal (marked v.tensor a)

abbrev translations (a : 𝔸[K]) := GL.translations (v.coordinate a)

theorem fixes_iff (a : 𝔸[K]) (c : ℝ) :
    v.translations a (.ofAdd c) ∈ v.stabilizer a ↔ valT c * v.value a = v.value a := by
  rw [GL.mem_fixing, ← (v.coordinate a).injective.eq_iff,
    GL.translations_apply, tensor_value]

theorem stabilizer_of_zero {a : 𝔸[K]} (h : v.coord a = 0) : v.stabilizer a = ⊤ := by
  rw [stabilizer, (tensor_zero_iff v a).mpr h, GL.fixing_zero]

theorem stabilizer_of_ne_zero {a : 𝔸[K]} (h : v.coord a ≠ 0) : v.stabilizer a = ⊥ := by
  apply GL.fixing_of_unit (v.coordinate a)
  rw [tensor_log _ h]
  exact (unitT _).isUnit

theorem translation_mem_iff (a : 𝔸[K]) (c : ℝ) :
    v.translations a (.ofAdd c) ∈ v.stabilizer a ↔ v.coord a = 0 ∨ c = 0 := by
  by_cases h : v.coord a = 0
  · rw [stabilizer_of_zero v h]
    exact iff_of_true (Subgroup.mem_top _) (Or.inl h)
  · rw [stabilizer_of_ne_zero v h, Subgroup.mem_bot,
      map_eq_one_iff _ (v.translations a).injective, or_iff_right h]
    exact Multiplicative.ofAdd.injective.eq_iff

/-- At a vanishing coordinate the stabilizer is the whole additive real group. -/
def stabilizerEquiv {a : 𝔸[K]} (h : v.coord a = 0) :
    ↥(v.stabilizer a) ≃* Multiplicative ℝ where
  toFun g := (v.translations a).symm g.val
  invFun c := ⟨v.translations a c, by rw [v.stabilizer_of_zero h]; trivial⟩
  left_inv g := Subtype.ext ((v.translations a).apply_symm_apply g.val)
  right_inv c := (v.translations a).symm_apply_apply c
  map_mul' g k := map_mul (v.translations a).symm g.val k.val

section ScalarExtension
variable (A : Type*) [CommSemiring A] [Algebra TropicalReal A]

/-- A free line stays free after arbitrary extension of the coefficients. -/
def coordinateOver (a : 𝔸[K]) :
    A ⊗[TropicalReal] v.line.fiber a ≃ₗ[A] A :=
  (LinearEquiv.baseChange TropicalReal A _ _ (v.coordinate a)).trans
    (TensorProduct.AlgebraTensorModule.rid TropicalReal A A)

theorem tensor_value_over (a : 𝔸[K]) :
    v.coordinateOver A a (markedOver A v.tensor a) = algebraMap TropicalReal A (v.value a) := by
  rw [coordinateOver, markedOver, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    tensor_value, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]

abbrev stabilizerOver (a : 𝔸[K]) := GL.fixing A (markedOver A v.tensor a)

theorem stabilizerOver_of_zero {a : 𝔸[K]} (h : v.coord a = 0) :
    v.stabilizerOver A a = ⊤ := by
  rw [stabilizerOver, markedOver, (tensor_zero_iff v a).mpr h, TensorProduct.tmul_zero,
    GL.fixing_zero]

theorem stabilizerOver_of_ne_zero {a : 𝔸[K]} (h : v.coord a ≠ 0) :
    v.stabilizerOver A a = ⊥ := by
  apply GL.fixing_of_unit (v.coordinateOver A a)
  rw [tensor_value_over, value_log _ h]
  exact (unitT _).isUnit.map (algebraMap TropicalReal A)

end ScalarExtension
end ArithmeticTensor.Place
