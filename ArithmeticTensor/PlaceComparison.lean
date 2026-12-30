module

public import ArithmeticTensor.PlaceTensor

/-!
# The image of the comparison at a single place

A tensor automorphism on all sheaves acts on the line by the local
absolute value of its recovered field multiplier. At a nonzero adèle
the only such multiplier is one. At the origin the image is exactly
the local character of the field units.
-/

@[expose] public section

open CategoryTheory NumberField
open scoped ArithmeticTensor NumberField.AdeleRing
noncomputable section
universe u

namespace ArithmeticTensor
open ESheaf

variable {K : Type u} [Field K] [NumberField K]

/-- Page 3 reconstruction, with the group law at each object. -/
def adeleIsotropy (a : 𝔸[K]) :
    ↥(MulAction.stabilizer Kˣ a) ≃* TensorAut (adeleScalars K) a where
  toFun k := Aut.of ((Groupoid.isoEquivHom (⟨a⟩ : FiberPoint (adeleScalars K)) ⟨a⟩).symm
    (show TensorIso (adeleScalars K) a a from (adeleReconstruction a a).symm ⟨k.val,k.property⟩))
  invFun η :=
    let k := adeleReconstruction a a (tensorIsoOfAut η)
    ⟨k.val,k.property⟩
  left_inv k := Subtype.ext (congrArg Subtype.val
    ((adeleReconstruction a a).apply_symm_apply ⟨k.val,k.property⟩))
  right_inv η := tensorIsoOfAut_injective _ _
    ((adeleReconstruction a a).symm_apply_apply (tensorIsoOfAut η))
  map_mul' k l := by
    apply tensorIsoOfAut_injective
    apply Subtype.ext
    apply Iso.ext
    exact (shift_mul (adeleScalars K) (x := a) (y := a) (z := a)
      l.val k.val l.property k.property).symm

namespace Place

variable (v : Place K)

abbrev comparison (a : 𝔸[K]) : TensorAut (adeleScalars K) a →* ↥(v.stabilizer a) :=
  ESheaf.comparison v.tensor a

theorem comparison_apply (a : 𝔸[K]) (k : MulAction.stabilizer Kˣ a) :
    (v.comparison a (adeleIsotropy a k)).val =
      v.translations a (.ofAdd (Real.log (v.absolute k.val.val))) := by
  apply LinearEquiv.ext
  intro z
  apply (v.coordinate a).injective
  exact (v.transport k.val (show k.val • a = a from k.property) z).trans
    (GL.translations_apply (v.coordinate a) _ z).symm

/-- Off the origin the comparison has trivial image. -/
theorem comparison_eq_one {a : 𝔸[K]} (ha : a ≠ 0) : v.comparison a = 1 := by
  have h : Subsingleton (TensorIso (adeleScalars K) a a) := adeleAutSubsingleton ha
  apply MonoidHom.ext
  intro η
  have e : η = 1 := tensorIsoOfAut_injective _ _ (h.elim _ _)
  rw [e, map_one]
  rfl

theorem comparison_range {a : 𝔸[K]} (ha : a ≠ 0) : (v.comparison a).range = ⊥ :=
  MonoidHom.range_eq_bot_iff.mpr (v.comparison_eq_one ha)

/-- For a nonzero adèle with vanishing v-coordinate every nonidentity
translation fixes the marked vector but fails to extend to all sheaves. -/
theorem nonextendible {a : 𝔸[K]} (ha : a ≠ 0) (h : v.coord a = 0) {c : ℝ} (hc : c ≠ 0) :
    v.translations a (.ofAdd c) ∈ v.stabilizer a ∧
      ¬ ∃ η : TensorAut (adeleScalars K) a,
        (v.comparison a η).val = v.translations a (.ofAdd c) := by
  refine ⟨(v.translation_mem_iff a c).mpr (Or.inl h), ?_⟩
  rintro ⟨η,e⟩
  rw [v.comparison_eq_one ha] at e
  have eq : v.translations a (.ofAdd c) = 1 := e.symm
  exact hc (congrArg Multiplicative.toAdd ((map_eq_one_iff _ (v.translations a).injective).mp eq))

/-- The example is realized over every number field at every place. -/
theorem punctured_example :
    v.punctured ≠ 0 ∧ v.coord v.punctured = 0 ∧
    MulAction.stabilizer Kˣ v.punctured = ⊥ ∧
    v.stabilizer v.punctured = ⊤ ∧ (v.comparison v.punctured).range = ⊥ :=
  ⟨v.punctured_ne_zero, v.coord_punctured, adele_stabilizer_of_ne_zero v.punctured_ne_zero,
    v.stabilizer_of_zero v.coord_punctured, v.comparison_range v.punctured_ne_zero⟩

theorem comparison_at_origin (g : v.stabilizer 0) :
    g ∈ (v.comparison 0).range ↔
      ∃ k : Kˣ, g.val = v.translations 0 (.ofAdd (Real.log (v.absolute k.val))) := by
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨η,rfl⟩
    obtain ⟨k,rfl⟩ := (adeleIsotropy 0).surjective η
    exact ⟨k.val, v.comparison_apply 0 k⟩
  · rintro ⟨k,h⟩
    let l : MulAction.stabilizer Kˣ (0 : 𝔸[K]) := ⟨k, smul_zero k⟩
    exact ⟨adeleIsotropy 0 l, Subtype.ext ((v.comparison_apply 0 l).trans h.symm)⟩

/-- Even at the origin a countable group of field multipliers cannot
give every real translation. -/
theorem comparison_surjective_iff (a : 𝔸[K]) :
    Function.Surjective (v.comparison a) ↔ v.coord a ≠ 0 := by
  constructor
  · intro hs h
    have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
    have : Countable Kˣ := Units.val_injective.countable
    have : Countable (TensorAut (adeleScalars K) a) := (adeleIsotropy a).surjective.countable
    exact not_countable (α := ℝ) (Multiplicative.toAdd.surjective.comp
      ((v.stabilizerEquiv h).surjective.comp hs)).countable
  · intro h g
    refine ⟨1, ?_⟩
    rw [map_one]
    apply Subtype.ext
    exact (Subgroup.mem_bot.mp (show g.val ∈ (⊥ : Subgroup _) from
      (v.stabilizer_of_ne_zero h).le g.property)).symm

end Place
end ArithmeticTensor
