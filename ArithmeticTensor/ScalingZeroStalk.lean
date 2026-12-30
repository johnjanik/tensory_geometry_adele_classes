module

public import ArithmeticTensor.ScalingInitialSlope

/-!
# The scalar stalk over zero (page 4)

For an abstract ordered rank-one group H the label h is a positive
element of H. The germ of a + kt gives (a, k • h) in the lexicographically
ordered group ℝ × H. This formula respects all changes of label, and
every element of H is a signed integral multiple of some positive label.
-/

@[expose] public section

open CategoryTheory Filter Topology
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite.Zero

open ArithmeticSite (OrderedRankOne RankGroup)
open LexScalar

variable (H : OrderedRankOne)

def label (x : (model H).H.Positive) : H.obj := (coords H).symm x.elem

theorem label_pos (x : (model H).H.Positive) : 0 < label H x := by
  rw [label, ← map_zero (coords H).symm]
  exact (coords H).symm.strictMono x.elem_pos

theorem label_times (n : ℕ+) (x : (model H).H.Positive) :
    label H (x.times n) = (n : ℕ) • label H x := by
  rw [label, RankGroup.Positive.elem_times, map_nsmul, label]

def multiples (x : (model H).H.Positive) : ℤ →+ H.obj :=
  AddMonoidHom.mk' (fun k : ℤ => k • label H x) (fun m n => add_smul m n _)

theorem multiples_strict (x : (model H).H.Positive) : StrictMono (multiples H x) :=
  fun _ _ h => zsmul_lt_zsmul_left (label_pos H x) h

def readChart (x : (model H).H.Positive) : charts →+* LexScalar H.obj :=
  (mapSlope (multiples H x) (multiples_strict H x)).comp initial

theorem readChart_line (x : (model H).H.Positive) (a : ℝ) (k : ℤ) :
    readChart H x (chartLine a k) = finite a (k • label H x) := by
  rw [readChart, RingHom.comp_apply, initial_line]
  rfl

theorem readChart_rescale (x : (model H).H.Positive) (n : ℕ+) (g : charts) :
    readChart H x (rescale n g) = readChart H (x.times n) g := by
  induction g using charts_induction with
  | zero => simp only [map_zero]
  | line a k =>
    rw [chartLine_rescale, readChart_line, readChart_line, label_times, mul_smul, natCast_zsmul]
  | sup f g hf hg => rw [map_add, map_add, map_add, hf, hg]

def presentation : (model H).Presentation (LexScalar H.obj) where
  send := readChart H
  rescale_eq := readChart_rescale H
  eq_iff x f g := by
    rw [readChart, RingHom.comp_apply, RingHom.comp_apply, (mapSlope_injective _ _).eq_iff,
      initial_eq_iff, place_eq]
  onto s := by
    rcases LexScalar.cases s with rfl | ⟨a, h, rfl⟩
    · obtain ⟨x⟩ := (inferInstance : Nonempty (model H).H.Positive)
      exact ⟨x, 0, map_zero _⟩
    · obtain ⟨x, k, hx⟩ := (model H).H.signed_positive (coords H h)
      have he : k • label H x = h := by
        rw [label, ← map_zsmul, hx, (coords H).symm_apply_apply]
      exact ⟨x, chartLine a k, by rw [readChart_line, he]⟩

/-- The second scalar stalk isomorphism, with the abstract group H and
Mathlib's lexicographic order on the product. -/
def stalkEquiv : (model H).stalk scalars.obj ≃+* MaxPlus (ℝ ×ₗ H.obj) :=
  (presentation H).equiv

theorem stalkEquiv_stage (x : (model H).H.Positive) (g : charts) :
    stalkEquiv H ((model H).stage x g) = readChart H x g :=
  (presentation H).equiv_stage x g

theorem stalkEquiv_line (x : (model H).H.Positive) (a : ℝ) (k : ℤ) :
    stalkEquiv H ((model H).stage x (chartLine a k)) = finite a (k • label H x) := by
  rw [stalkEquiv_stage, readChart_line]

theorem stalkEquiv_germ {U : Domain} (x : (model H).fiber.obj U) (s : functions U)
    (V : Domain) (hv : 0 ∈ V.opens) (a : ℝ) (k : ℤ)
    (hs : ∀ y : U.opens, y.val ∈ V.opens → s.val y = affine a k y.val) :
    stalkEquiv H ((model H).scalarGerm x s) = finite a (k • label H x.val) := by
  rw [(model H).stage_local x s (chartLine a k) V hv hs, stalkEquiv_line]

theorem project_stalkEquiv (s : (model H).stalk scalars.obj) :
    project H.obj (stalkEquiv H s) = (model H).character s := by
  obtain ⟨x, g, rfl⟩ := (model H).stage_cases s
  rw [stalkEquiv_stage, readChart, RingHom.comp_apply, project_mapSlope,
    project_initial, Model.character_stage, place_eq]

variable (K : OrderedRankOne)

theorem label_natural (f : H ⟶ K) (x : (model H).H.Positive) :
    label K ((zeroPoints.map f).hom.onCone x) = f.hom (label H x) :=
  siteMap_apply H K f (U := whole) trivial ((model H).global x)

/-- In particular an order automorphism at zero fixes the intercept
and acts by its given action on the outgoing slope. -/
theorem stalkEquiv_natural (f : H ⟶ K) (s : (model H).stalk scalars.obj) :
    stalkEquiv K ((inverseImageHom H K f).app scalars.obj s) =
      mapSlope f.hom f.strict (stalkEquiv H s) := by
  obtain ⟨x, g, rfl⟩ := (model H).stage_cases s
  change stalkEquiv K ((Model.fibers.map (zeroPoints.map f)).app scalars.obj
    ((model H).stage x g)) = _
  rw [Model.map_stage, stalkEquiv_stage, stalkEquiv_stage]
  induction g using charts_induction with
  | zero => simp only [map_zero]
  | line a k =>
    rw [readChart_line, readChart_line, label_natural, mapSlope_finite, map_zsmul]
  | sup p q hp hq => rw [map_add, map_add, map_add, hp, hq]

end ArithmeticTensor.ScalingSite.Zero
