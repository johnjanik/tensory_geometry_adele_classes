module

public import ArithmeticTensor.ContinuousSection
public import ArithmeticTensor.PlaceTensor
public import ArithmeticTensor.FunctionLocal

/-!
# Descent and an obstruction at the fixed adèle

On a character line, sections are exactly continuous tropical functions
transforming by that character. At every place the character is nontrivial.
Consequently every descended tensor on that line vanishes at the origin.
-/

@[expose] public section

open CategoryTheory NumberField
open scoped NumberField.AdeleRing
noncomputable section
universe u

namespace ArithmeticTensor

open ESheaf

namespace CharacterLine

variable {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  (χ : G →* TropicalRealˣ) (t : unit (ContinuousScalars.base TropicalReal G X) ⟶ line χ X)

theorem continuous_coordinate : Continuous (fun x => coordinate χ x (marked t x)) := by
  have h (x : X) : coordinate χ x (marked t x) = (underlying t x).val.value := by
    rw [underlying_marked]
    exact coordinate_germ χ x (underlying t x)
  simp_rw [h]
  exact continuous_iff_continuousAt.mpr fun x => continuousAt_value (underlying_good t x)

theorem equivariant_coordinate (g : G) (x : X) :
    coordinate χ (g • x) (marked t (g • x)) =
      (χ g : TropicalReal) * coordinate χ x (marked t x) := by
  rw [marked_invariant t g x, coordinate_transport]

theorem descends_iff (f : X → TropicalReal) :
    (∃! t : unit (ContinuousScalars.base TropicalReal G X) ⟶ line χ X,
      ∀ x, coordinate χ x (marked t x) = f x) ↔
      Continuous f ∧ ∀ (g : G) (x : X), f (g • x) = (χ g : TropicalReal) * f x := by
  constructor
  · rintro ⟨t, ht, _⟩
    rw [← funext ht]
    exact ⟨continuous_coordinate χ t, equivariant_coordinate χ t⟩
  · rintro ⟨hc, he⟩
    refine ⟨tensor χ f hc he, fun x => coordinate_tensor χ f hc x he, ?_⟩
    intro u hu
    apply marked_ext (finiteLocallyFree_line χ X)
    intro x
    exact (coordinate χ x).injective ((hu x).trans (coordinate_tensor χ f hc x he).symm)

theorem zero_of_fixed {x : X} (g : G) (hp : g • x = x) (hg : (χ g : TropicalReal) ≠ 1) :
    marked t x = 0 := by
  have h := coordinate_transport χ g hp (marked t x)
  rw [marked_fixed t g hp] at h
  apply (coordinate χ x).injective
  rw [map_zero]
  apply tropicalExp.injective
  change tropicalExp _ = 0
  by_contra hn
  apply hg
  apply tropicalExp.injective
  rw [Place.exp_one]
  apply mul_right_cancel₀ hn
  rw [one_mul, ← tropicalExp_mul, ← h]

end CharacterLine

namespace Place

variable {K : Type u} [Field K] [NumberField K] (v : Place K)

theorem absolute_nontrivial : v.absolute.IsNontrivial := by
  cases v with
  | infinite w => exact w.isNontrivial
  | finite w =>
    obtain ⟨a, ha, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.maximalIdeal.ne_bot
    refine ⟨algebraMap (𝓞 K) K a, RingOfIntegers.coe_ne_zero_iff.mpr hn, ?_⟩
    change w _ ≠ 1
    rw [← w.norm_embedding_eq]
    exact ((FinitePlace.norm_lt_one_iff_mem K w.maximalIdeal a).mpr ha).ne

theorem every_tensor_zero (t : unit (adeleScalars K) ⟶ v.line) : marked t 0 = 0 := by
  obtain ⟨a, ha⟩ := v.absolute_nontrivial.exists_abv_gt_one
  let k := Units.mk0 a (v.absolute.pos_iff.mp (zero_lt_one.trans ha))
  apply CharacterLine.zero_of_fixed v.character t k (smul_zero k)
  intro e
  have h := congrArg tropicalExp e
  rw [character_val, exp_value, exp_one] at h
  have h' : ‖v.coord (algebraMap K 𝔸[K] k.val)‖ = 1 := NNReal.coe_eq_one.mpr h
  rw [norm_principal] at h'
  exact ha.ne h'.symm

end Place

namespace FunctionAdeles.Place

variable (F : Type*) [Field F] [Finite F] {K : Type u} [Field K] [Algebra F K]
  [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]
  (v : Place K)

theorem every_tensor_zero (t : unit (adeleScalars F K) ⟶ v.line F) : marked t 0 = 0 := by
  obtain ⟨a, ha⟩ := v.nontrivial.exists_abv_gt_one
  let k := Units.mk0 a (v.abv.pos_iff.mp (zero_lt_one.trans ha))
  apply CharacterLine.zero_of_fixed (v.character F) t k (smul_zero k)
  intro e
  have h := congrArg tropicalExp e
  change tropicalExp (v.value F (algebraMap K (AdeleRing F K) k.val)) = tropicalExp 1 at h
  rw [exp_value, AdeleRing.algebraMap_apply, ArithmeticTensor.Place.exp_one] at h
  have h' : ‖algebraMap K v.Completion k.val‖ = 1 := NNReal.coe_eq_one.mpr h
  rw [norm_diagonal] at h'
  exact ha.ne h'.symm

end FunctionAdeles.Place
end ArithmeticTensor
