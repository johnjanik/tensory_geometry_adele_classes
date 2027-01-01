module

public import ArithmeticTensor.LineDescent

/-!
# An equivariant family that fails continuity

On the trivial character line, the indicator of the fixed origin
satisfies every transport equation. It descends exactly when the origin
is isolated. We exclude this on both kinds of adèle ring by varying
a single local coordinate.
-/

@[expose] public section

open Filter CategoryTheory
open scoped RestrictedProduct
noncomputable section
universe u

namespace ArithmeticTensor

open ESheaf

def originIndicator {X : Type*} [Zero X] : X → TropicalReal :=
  ({0} : Set X).indicator (fun _ => 1)

theorem originIndicator_invariant {G X : Type*} [Group G] [AddMonoid X]
    [DistribMulAction G X] (g : G) (x : X) :
    originIndicator (g • x) = originIndicator x := by
  classical
  simp only [originIndicator, Set.indicator_apply, Set.mem_singleton_iff, smul_eq_zero_iff_eq]

theorem originIndicator_descends_iff (G X : Type u) [Group G] [AddMonoid X]
    [DistribMulAction G X] [TopologicalSpace X] [T1Space X] [ContinuousConstSMul G X] :
    (∃ t : unit (ContinuousScalars.base TropicalReal G X) ⟶
        CharacterLine.line (1 : G →* TropicalRealˣ) X,
      ∀ x, CharacterLine.coordinate 1 x (marked t x) = originIndicator x) ↔
      IsOpen ({0} : Set X) := by
  constructor
  · rintro ⟨t, ht⟩
    have hc : Continuous (originIndicator (X := X)) := by
      rw [← funext ht]
      exact CharacterLine.continuous_coordinate 1 t
    have he : {x : X | originIndicator x ≠ 0} = {0} := by
      classical
      ext x
      by_cases h : x = 0 <;> simp [originIndicator, h]
    rw [← he]
    exact isOpen_ne_fun hc continuous_const
  · intro ho
    have hc : IsClopen ({0} : Set X) := ⟨isClosed_singleton, ho⟩
    apply ExistsUnique.exists
    apply (CharacterLine.descends_iff 1 originIndicator).mpr
    exact ⟨hc.continuous_indicator continuous_const,
      fun g x => by rw [originIndicator_invariant]; simp⟩

private theorem nonisolated_of_completion {K X : Type*} [Field K] [Zero X] [TopologicalSpace X]
    {w : AbsoluteValue K ℝ} (hw : w.IsNontrivial)
    (e : w.Completion → X) (he : Continuous e) (hz : ∀ z, e z = 0 ↔ z = 0) :
    ¬ IsOpen ({0} : Set X) := by
  obtain ⟨a, ha⟩ := hw.exists_abv_gt_one
  let : NontriviallyNormedField w.Completion :=
    { (inferInstance : NormedField w.Completion) with
      non_trivial := ⟨algebraMap K w.Completion a, by rwa [FunctionAdeles.norm_diagonal]⟩ }
  intro h
  have h0 : e ⁻¹' {0} = {0} := Set.ext hz
  exact not_isOpen_singleton (0 : w.Completion) (h0 ▸ h.preimage he)

section NumberFields

open NumberField
open scoped NumberField.AdeleRing

theorem adele_zero_not_isolated (K : Type u) [Field K] [NumberField K] :
    ¬ IsOpen ({0} : Set 𝔸[K]) := by
  classical
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let e (z : w.Completion) : 𝔸[K] := (Pi.single w z, 0)
  apply nonisolated_of_completion w.isNontrivial e
  · have h : Continuous (fun z : w.Completion =>
        (Pi.single w z : ∀ v : InfinitePlace K, v.Completion)) :=
      continuous_const.update w continuous_id
    exact h.prodMk continuous_const
  · intro z
    constructor
    · intro hz
      exact (Pi.single_eq_same (M := fun v : InfinitePlace K => v.Completion) w z).symm.trans
        (congrArg (fun a : 𝔸[K] => a.1 w) hz)
    · rintro rfl
      exact Prod.ext (Pi.single_zero w) rfl

theorem adele_originIndicator_not_descended (K : Type u) [Field K] [NumberField K] :
    ¬ ∃ t : unit (adeleScalars K) ⟶ CharacterLine.line (1 : Kˣ →* TropicalRealˣ) 𝔸[K],
      ∀ a, CharacterLine.coordinate 1 a (marked t a) = originIndicator a := by
  have := adeleHausdorff K
  exact (originIndicator_descends_iff Kˣ 𝔸[K]).not.mpr (adele_zero_not_isolated K)

end NumberFields

namespace FunctionAdeles

variable (F : Type*) (K : Type u) [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

omit [IsScalarTower F (RatFunc F) K] in
theorem adele_zero_not_isolated : ¬ IsOpen ({0} : Set (AdeleRing F K)) := by
  classical
  obtain ⟨w, _⟩ := infinity_nonempty F K
  let A (v : Place K) := (v.integers F : Set v.Completion)
  have hc : cofinite ≤ 𝓟 ({w}ᶜ : Set (Place K)) := le_principal_iff.mpr (by simp)
  let s (z : w.Completion) : Πʳ v : Place K, [v.Completion, A v]_[𝓟 {w}ᶜ] :=
    ⟨Pi.single w z, eventually_principal.mpr fun v hv => by
      rw [Pi.single_eq_of_ne (Set.mem_compl_singleton_iff.mp hv)]
      exact (v.integers F).zero_mem⟩
  let e (z : w.Completion) : AdeleRing F K :=
    RestrictedProduct.inclusion Place.Completion A hc (s z)
  apply nonisolated_of_completion w.nontrivial e
  · have hs : Continuous s := RestrictedProduct.continuous_rng_of_principal.mpr
      (continuous_const.update w continuous_id)
    exact (RestrictedProduct.continuous_inclusion hc).comp hs
  · intro z
    constructor
    · intro hz
      exact (Pi.single_eq_same (M := Place.Completion) w z).symm.trans
        (congrArg (fun a : AdeleRing F K => a w) hz)
    · rintro rfl
      exact DFunLike.coe_injective (Pi.single_zero w)

theorem adele_originIndicator_not_descended :
    ¬ ∃ t : unit (adeleScalars F K) ⟶ CharacterLine.line (1 : Kˣ →* TropicalRealˣ) (AdeleRing F K),
      ∀ a, CharacterLine.coordinate 1 a (marked t a) = originIndicator a :=
  (originIndicator_descends_iff Kˣ (AdeleRing F K)).not.mpr (adele_zero_not_isolated F K)

end FunctionAdeles
end ArithmeticTensor
