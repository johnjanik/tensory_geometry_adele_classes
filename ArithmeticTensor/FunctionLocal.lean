module

public import ArithmeticTensor.FunctionIdele
public import ArithmeticTensor.FunctionIsotropy
public import ArithmeticTensor.LocallyFree

/-!
# Local tropical sections on the function-field adèles

Each place supplies a continuous character line. In its trivialization a
reconstructed arrow acts by the local absolute value of its multiplier,
in tropical coordinates. A vanishing coordinate gives a concrete example
of a single fiber failing to be faithful (page 2).
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.FunctionAdeles

open ESheaf FiniteFree

variable (F : Type*) [Field F] [Finite F] {K : Type*} [Field K] [Algebra F K]

section

variable [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

variable (K) in
/-- The category V_K of page 2. -/
abbrev AdeleLocallyFree := FiniteLocallyFree (adeleScalars F K)

variable {F}

abbrev adeleFiniteFiber (a : AdeleRing F K) := finiteFiber (adeleScalars F K) a

theorem adeleFiniteFiber_jointly_faithful {E H : AdeleLocallyFree F K} {f g : E ⟶ H}
    (h : ∀ a, (adeleFiniteFiber a).map f = (adeleFiniteFiber a).map g) : f = g :=
  finiteFiber_jointly_faithful h

end

namespace Place

variable (v : Place K)

/-- The extended logarithm of the local norm, also at local zero. -/
def value : AdeleRing F K →*₀ TropicalReal where
  toFun a := tropicalExp.symm ‖a v‖₊
  map_zero' := by
    change tropicalExp.symm ‖(0 : v.Completion)‖₊ = 0
    rw [nnNorm_zero]
    exact tropicalExp.symm_apply_eq.mpr rfl
  map_one' := by
    change tropicalExp.symm ‖(1 : v.Completion)‖₊ = 1
    rw [nnNorm_one]
    exact tropicalExp.symm_apply_eq.mpr (NNReal.eq Real.exp_zero.symm)
  map_mul' a b := by
    apply tropicalExp.injective
    change tropicalExp (tropicalExp.symm ‖a v * b v‖₊) = _
    rw [tropicalExp_mul, tropicalExp.apply_symm_apply, tropicalExp.apply_symm_apply,
      tropicalExp.apply_symm_apply, nnNorm_mul]

theorem continuous_value : Continuous (v.value F) :=
  tropicalExp.symm.continuous.comp (AdeleRing.continuous_coord F K v).nnNorm

theorem exp_value (a : AdeleRing F K) : tropicalExp (v.value F a) = ‖a v‖₊ :=
  tropicalExp.apply_symm_apply _

theorem value_zero_iff (a : AdeleRing F K) : v.value F a = 0 ↔ a v = 0 := by
  rw [← tropicalExp.injective.eq_iff, exp_value, show tropicalExp 0 = 0 from rfl, nnNorm_eq_zero]

variable [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

def character : Kˣ →* TropicalRealˣ :=
  (Units.map (v.value F).toMonoidHom).comp (principalIdele F K)

theorem character_log (k : Kˣ) :
    (v.character F k : TropicalReal) = valT (Real.log (v.abv k.val)) := by
  apply tropicalExp.injective
  change tropicalExp (v.value F (algebraMap K (AdeleRing F K) k.val)) = _
  rw [exp_value, AdeleRing.algebraMap_apply]
  exact NNReal.eq ((norm_diagonal _ _).trans (Real.exp_log (v.abv.pos_iff.mpr k.ne_zero)).symm)

theorem equivariant (k : Kˣ) (a : AdeleRing F K) :
    v.value F (k • a) = (v.character F k : TropicalReal) * v.value F a := by
  rw [Units.smul_def, Algebra.smul_def, map_mul]
  rfl

abbrev line : AdeleSheaf F K := CharacterLine.line (v.character F) (AdeleRing F K)

def tensor : unit (adeleScalars F K) ⟶ v.line F :=
  CharacterLine.tensor (v.character F) (v.value F) (v.continuous_value F) (v.equivariant F)

abbrev coordinate (a : AdeleRing F K) : (v.line F).fiber a ≃ₗ[TropicalReal] TropicalReal :=
  CharacterLine.coordinate (v.character F) a

theorem tensor_value (a : AdeleRing F K) :
    v.coordinate F a (marked (v.tensor F) a) = v.value F a :=
  CharacterLine.coordinate_tensor _ _ _ a _

theorem tensor_zero_iff (a : AdeleRing F K) : marked (v.tensor F) a = 0 ↔ a v = 0 := by
  rw [← (v.coordinate F a).injective.eq_iff, map_zero, tensor_value, value_zero_iff]

/-- On the local line every component is translation by log |k|ᵥ. -/
theorem reconstruction_on_line {a b : AdeleRing F K} (η : TensorIso (adeleScalars F K) a b)
    (z : (v.line F).fiber a) :
    v.coordinate F b (component η.val.hom (v.line F) z) =
      valT (Real.log (v.abv (adeleReconstruction a b η).val.val)) * v.coordinate F a z := by
  rw [adeleReconstruction_apply, ← v.character_log F]
  exact CharacterLine.coordinate_transport _ _ _ z

private def zeroTensor : unit (adeleScalars F K) ⟶ v.line F :=
  CharacterLine.tensor (v.character F) (fun _ => 0) continuous_const (by simp)

private theorem zeroTensor_value (a : AdeleRing F K) :
    v.coordinate F a (marked (v.zeroTensor F) a) = 0 :=
  CharacterLine.coordinate_tensor _ _ _ a _

/-- The section is different from zero at 1, but the two maps agree
on the entire evaluated unit fiber whenever the v-coordinate vanishes. -/
private theorem not_injective_of_zero {a : AdeleRing F K} (ha : a v = 0) :
    ¬ Function.Injective (fun t : unit (adeleScalars F K) ⟶ v.line F => (adeleFiber a).map t) := by
  intro hi
  have h : (adeleFiber a).map (v.tensor F) = (adeleFiber a).map (v.zeroTensor F) := by
    apply SemimoduleCat.hom_ext
    change fiberMap (v.tensor F) a = fiberMap (v.zeroTensor F) a
    apply LinearMap.ext
    intro z
    let B := adeleScalars F K
    have hz : z = unitEquiv B a z • unitVec B a := by
      apply (unitEquiv B a).injective
      rw [map_smul, unitEquiv_unitVec, smul_eq_mul, mul_one]
    rw [hz, map_smul, map_smul]
    apply congrArg
    apply (v.coordinate F a).injective
    exact (v.tensor_value F a).trans (((v.value_zero_iff F a).mpr ha).trans
      (v.zeroTensor_value F a).symm)
  have e := hi (a₁ := v.tensor F) (a₂ := v.zeroTensor F) h
  have h1 := v.tensor_value F 1
  rw [e, zeroTensor_value, map_one] at h1
  exact zero_ne_one h1

theorem not_faithful_of_zero {a : AdeleRing F K} (ha : a v = 0) :
    ¬ (adeleFiber a).Faithful :=
  fun _ => v.not_injective_of_zero F ha (fun _ _ h => (adeleFiber a).map_injective h)

theorem finite_not_faithful_of_zero {a : AdeleRing F K} (ha : a v = 0) :
    ¬ (adeleFiniteFiber a).Faithful := by
  intro hf
  apply v.not_injective_of_zero F ha
  intro t u he
  let I : AdeleLocallyFree F K := ⟨_, finiteLocallyFree_unit _⟩
  let L : AdeleLocallyFree F K := ⟨_, finiteLocallyFree_line (v.character F) _⟩
  have e : (ObjectProperty.homMk t : I ⟶ L) = ObjectProperty.homMk u :=
    (adeleFiniteFiber a).map_injective he
  exact congrArg (fun f : I ⟶ L => f.hom) e

end Place

variable (K) [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

theorem not_faithful_origin : ¬ (adeleFiber (0 : AdeleRing F K)).Faithful := by
  obtain ⟨v, _⟩ := infinity_nonempty F K
  exact v.not_faithful_of_zero F rfl

end ArithmeticTensor.FunctionAdeles
