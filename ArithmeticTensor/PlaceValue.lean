module

public import ArithmeticTensor.AdeleReconstruction
public import ArithmeticTensor.ArithmeticFree

/-!
# A logarithmic absolute value on the full adèle ring (page 8)

Use the actual infinite and finite completions of a number field. The
inverse of the tropical exponential handles the zero coordinate without
a continuity assumption on the ordinary logarithm at zero.
-/

@[expose] public section

open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing RestrictedProduct ArithmeticTensor NNReal
noncomputable section
universe u

namespace ArithmeticTensor

/-- The places indexing the two factors of the adèle ring. -/
inductive Place (K : Type u) [Field K] [NumberField K] where
  | infinite (v : InfinitePlace K)
  | finite (v : FinitePlace K)

namespace Place
open FiniteFree

variable {K : Type u} [Field K] [NumberField K]

def Completion : Place K → Type u
  | infinite v => v.Completion
  | finite v => v.maximalIdeal.adicCompletion K

instance (v : Place K) : NormedField v.Completion := by
  cases v with
  | infinite v => exact inferInstanceAs (NormedField v.Completion)
  | finite v => exact inferInstanceAs (NormedField (v.maximalIdeal.adicCompletion K))

def absolute : Place K → AbsoluteValue K ℝ
  | infinite v => v.val
  | finite v => v.val

def coord (v : Place K) : 𝔸[K] →+* v.Completion := by
  cases v with
  | infinite v =>
    exact { toFun := fun a => a.1 v
            map_zero' := rfl
            map_one' := rfl
            map_mul' := fun _ _ => rfl
            map_add' := fun _ _ => rfl }
  | finite v =>
    exact { toFun := fun a => a.2 v.maximalIdeal
            map_zero' := rfl
            map_one' := rfl
            map_mul' := fun _ _ => rfl
            map_add' := fun _ _ => rfl }

variable (v : Place K)

theorem continuous_coord : Continuous v.coord := by
  cases v with
  | infinite w =>
    have h : Continuous (fun a : InfiniteAdeleRing K => a w) := continuous_apply w
    exact h.comp (continuous_fst (Y := FiniteAdeleRing (𝓞 K) K))
  | finite w =>
    have h : Continuous (fun a : FiniteAdeleRing (𝓞 K) K => a w.maximalIdeal) :=
      RestrictedProduct.continuous_eval w.maximalIdeal
    exact h.comp (continuous_snd (X := InfiniteAdeleRing K))

theorem norm_principal (x : K) :
    ‖v.coord (algebraMap K 𝔸[K] x)‖ = v.absolute x := by
  cases v with
  | infinite w =>
    change ‖(algebraMap K 𝔸[K] x).1 w‖ = w x
    rw [AdeleRing.algebraMap_fst_apply, AbsoluteValue.Completion.norm_coe]
    rfl
  | finite w => exact w.norm_embedding_eq x

theorem exp_one : tropicalExp 1 = 1 := NNReal.eq (Real.exp_zero)

/-- The extended log of the local norm, valued in the max-plus semiring. -/
def value : 𝔸[K] →*₀ TropicalReal where
  toFun a := tropicalExp.symm ‖v.coord a‖₊
  map_zero' := by rw [map_zero, nnNorm_zero]; exact tropicalExp.symm_apply_eq.mpr rfl
  map_one' := by rw [map_one, nnNorm_one]; exact tropicalExp.symm_apply_eq.mpr exp_one.symm
  map_mul' a b := by
    apply tropicalExp.injective
    rw [tropicalExp_mul, tropicalExp.apply_symm_apply, tropicalExp.apply_symm_apply,
      tropicalExp.apply_symm_apply, map_mul, nnNorm_mul]

theorem continuous_value : Continuous v.value :=
  tropicalExp.symm.continuous.comp v.continuous_coord.nnNorm

theorem exp_value (a : 𝔸[K]) : tropicalExp (v.value a) = ‖v.coord a‖₊ :=
  tropicalExp.apply_symm_apply _

theorem value_zero_iff (a : 𝔸[K]) : v.value a = 0 ↔ v.coord a = 0 := by
  rw [← tropicalExp.injective.eq_iff, exp_value, show tropicalExp 0 = 0 from rfl, nnNorm_eq_zero]

theorem value_log {a : 𝔸[K]} (ha : v.coord a ≠ 0) :
    v.value a = valT (Real.log ‖v.coord a‖) := by
  apply tropicalExp.injective
  rw [exp_value]
  exact NNReal.eq (Real.exp_log (norm_pos_iff.mpr ha)).symm

/-- The character used for the linearization of the trivial line. -/
def character : Kˣ →* TropicalRealˣ :=
  (Units.map v.value.toMonoidHom).comp (IdeleGroup.unitEmbedding (𝓞 K) K)

theorem character_val (k : Kˣ) :
    (v.character k : TropicalReal) = v.value (algebraMap K 𝔸[K] k.val) := rfl

theorem character_log (k : Kˣ) :
    (v.character k : TropicalReal) = valT (Real.log (v.absolute k.val)) := by
  have h : v.coord (algebraMap K 𝔸[K] k.val) ≠ 0 :=
    fun e => (v.character k).ne_zero ((v.value_zero_iff _).mpr e)
  rw [character_val, value_log v h, norm_principal]

theorem equivariant (k : Kˣ) (a : 𝔸[K]) :
    v.value (k • a) = (v.character k : TropicalReal) * v.value a := by
  rw [Units.smul_def, Algebra.smul_def, map_mul, character_val]

/-- An explicit adèle with just the chosen component zero. -/
def punctured : Place K → 𝔸[K]
  | infinite w => AdeleRing.ofCompletion (𝓞 K) K w 0
  | finite w => AdeleRing.ofAdicCompletion (𝓞 K) K w.maximalIdeal 0

theorem coord_punctured : v.coord v.punctured = 0 := by
  cases v with
  | infinite w =>
    let := Classical.decEq (InfinitePlace K)
    exact Pi.mulSingle_eq_same (M := fun i : InfinitePlace K => i.Completion) w 0
  | finite w =>
    let := Classical.decEq (HeightOneSpectrum (𝓞 K))
    exact Pi.mulSingle_eq_same (M := fun i : HeightOneSpectrum (𝓞 K) => i.adicCompletion K)
      w.maximalIdeal 0

theorem coord_punctured_other {w : Place K} (h : w ≠ v) :
    w.coord v.punctured = 1 := by
  cases v with
  | infinite u =>
    cases w with
    | infinite w =>
      let := Classical.decEq (InfinitePlace K)
      exact Pi.mulSingle_eq_of_ne (M := fun i : InfinitePlace K => i.Completion)
        (show w ≠ u from fun e => h (congrArg infinite e)) 0
    | finite _ => rfl
  | finite u =>
    cases w with
    | infinite _ => rfl
    | finite w =>
      let := Classical.decEq (HeightOneSpectrum (𝓞 K))
      have ne : w.maximalIdeal ≠ u.maximalIdeal :=
        fun e => h (congrArg finite (FinitePlace.maximalIdeal_injective e))
      exact Pi.mulSingle_eq_of_ne (M := fun i : HeightOneSpectrum (𝓞 K) => i.adicCompletion K)
        ne 0

theorem other : ∃ w : Place K, w ≠ v := by
  cases v with
  | infinite u =>
    obtain ⟨I,hI⟩ := Ideal.exists_maximal (𝓞 K)
    let p : HeightOneSpectrum (𝓞 K) :=
      ⟨I, hI.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField K)⟩
    exact ⟨finite (FinitePlace.mk p), by nofun⟩
  | finite _ => exact ⟨infinite (Classical.choice inferInstance), by nofun⟩

theorem punctured_ne_zero : v.punctured ≠ 0 := by
  obtain ⟨w,h⟩ := v.other
  intro e
  have he := v.coord_punctured_other h
  rw [e, map_zero] at he
  exact zero_ne_one he

end Place
end ArithmeticTensor
