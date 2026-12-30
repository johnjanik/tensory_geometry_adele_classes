module

public import ArithmeticTensor.ScalingAdele
public import ArithmeticTensor.AdeleReconstruction

/-!
# Boundary cases and the effect of the finite unit quotient

The zero adèle gives ℚ with Boolean character. The unit adèle gives ℤ
with its ordinary inclusion. Distinct finite integral units are identified
on both sites, while the full adèle fiber functors distinguish them.
-/

@[expose] public section

open NumberField IsDedekindDomain HeightOneSpectrum CategoryTheory
open scoped ArithmeticTensor NumberField.AdeleRing
noncomputable section

namespace ArithmeticTensor.RationalAdele

theorem subgroup_zero : subgroup 0 = ⊤ := by
  apply top_unique
  intro q _ v
  have h : size 0 v = 0 := map_zero Valued.v
  rw [h, mul_zero]
  exact zero_le_one

theorem mem_subgroup_one (q : ℚ) :
    q ∈ subgroup 1 ↔ ∃ n : ℤ, (n : ℚ) = q := by
  have h (v : Prime) : size 1 v = 1 := map_one Valued.v
  simp only [mem_subgroup, h, mul_one]
  constructor
  · intro hv
    obtain ⟨r, hr⟩ := mem_integers_of_valuation_le_one ℚ q hv
    exact ⟨Rat.ringOfIntegersEquiv r, (Rat.ringOfIntegersEquiv_apply_coe r).trans hr⟩
  · rintro ⟨n, rfl⟩ v
    rw [← Rat.ringOfIntegersEquiv_symm_apply_coe n]
    exact v.valuation_le_one _

theorem boolean_iff (a : 𝔸[ℚ]) :
    (valued a).χ = RankOne.boolean (valued a).H.carrier ↔ arch a = 0 := by
  have hb : RankOne.restriction (RankOne.boolean (valued a).H.carrier) = 0 :=
    RankOne.restriction_character _ (fun _ _ _ => le_rfl)
  rw [← RankOne.restriction_injective.eq_iff, hb]
  have hw : RankOne.restriction (valued a).χ =
      RankOne.weightMap (valued a).H.carrier |arch a| :=
    AddMonoidHom.ext (valued_restriction a)
  have hz : RankOne.weightMap (valued a).H.carrier 0 = 0 :=
    AddMonoidHom.ext fun q => zero_mul ((q : ℚ) : ℝ)
  rw [hw, ← hz, (RankOne.weightMap_injective _).eq_iff, abs_eq_zero]

theorem unit_character :
    (valued 1).χ = RankOne.inclusion (valued 1).H.carrier := by
  apply RankOne.restriction_injective
  have hi : RankOne.restriction (RankOne.inclusion (valued 1).H.carrier) =
      (Rat.castHom ℝ).toAddMonoidHom.comp (valued 1).H.carrier.subtype :=
    RankOne.restriction_character _ (fun _ _ h => Rat.cast_mono h)
  rw [hi]
  apply AddMonoidHom.ext
  intro q
  rw [valued_restriction, map_one, abs_one, one_mul]
  rfl

/-- Membership in the finite integral unit subgroup of the full idèles. -/
theorem mem_integralIdele_range (u : 𝔸[ℚ]ˣ) :
    u ∈ integralIdele.range ↔ arch u.val = 1 ∧ ∀ v, size u.val.2 v = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨arch_integralIdele w, size_integralPart w⟩
  · rintro ⟨h, hv⟩
    have he : subgroup 1 = subgroup u.val.2 := (subgroup_eq_iff _ _).mpr fun v =>
      (show size 1 v = 1 from map_one Valued.v).trans (hv v).symm
    obtain ⟨w, hw⟩ := (subgroup_eq_iff_unit _ _).mp he
    rw [one_mul] at hw
    exact ⟨w, Units.ext (ext ((arch_integralIdele w).trans h.symm) hw)⟩

theorem class_integralIdele (u : IntegralUnits) :
    doubleClass (integralIdele u) = doubleClass 1 :=
  ((doubleClass_eq _ _).mpr ⟨1, u, by rw [one_smul, one_mul]⟩).symm

/-- At real coordinate one a principal multiplier between two such idèles must be one. -/
theorem full_tensorIso_iff (u w : IntegralUnits) :
    Nonempty (ESheaf.TensorIso (adeleScalars ℚ) (integralIdele u) (integralIdele w)) ↔ u = w := by
  rw [(adeleReconstruction _ _).nonempty_congr]
  constructor
  · rintro ⟨k, hk⟩
    have he := congrArg arch hk
    rw [Units.smul_def, Algebra.smul_def, map_mul, arch_principal, arch_integralIdele,
      arch_integralIdele, mul_one] at he
    have hk' : k = 1 := Units.ext (Rat.cast_injective (α := ℝ) (he.trans Rat.cast_one.symm))
    rw [hk', one_smul] at hk
    exact integralIdele_injective (Units.ext hk)
  · rintro rfl
    exact ⟨1, one_smul _ _⟩

theorem finite_sign_ne_one : (-1 : IntegralUnits) ≠ 1 := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (𝓞 ℚ)
  let v : Prime :=
    ⟨I, hI.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField ℚ)⟩
  intro he
  have h : (-1 : v.adicCompletion ℚ) = 1 :=
    congrArg (fun u : IntegralUnits => (u v).val.val) he
  have h' : (-1 : ℚ) = 1 := by
    apply (algebraMap ℚ (v.adicCompletion ℚ)).injective
    rw [map_neg, map_one, h]
  exact (by norm_num : (-1 : ℚ) ≠ 1) h'

/-- An explicit pair of representatives separated by the full quotient
and identified by both tropical point classifications. -/
theorem finite_sign_example :
    let a := (integralIdele (-1) : 𝔸[ℚ])
    Nonempty (arithmeticPoint a ≅ arithmeticPoint 1) ∧
    Nonempty (scalingPoint a ≅ scalingPoint 1) ∧
    ¬ Nonempty (ESheaf.TensorIso (adeleScalars ℚ) a 1) := by
  have h := class_integralIdele (-1)
  refine ⟨(arithmetic_iso_iff _ _).mpr h, (scaling_iso_iff _ _).mpr h, ?_⟩
  have hn := mt (full_tensorIso_iff (-1) 1).mp finite_sign_ne_one
  rwa [map_one, Units.val_one] at hn

end ArithmeticTensor.RationalAdele
