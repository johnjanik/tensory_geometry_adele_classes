module

public import ArithmeticTensor.FunctionReconstruction
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# The topological presentation of the recovered arrows

Page 3 prescribes the topology separately from abstract reconstruction.
Give each fixed multiplier a copy of the source space. The resulting
tensor arrows have étale source and target, and the groupoid operations
are continuous for this topology.
-/

@[expose] public section

open CategoryTheory Filter Topology
noncomputable section

namespace ArithmeticTensor.FunctionAdeles

open ESheaf

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

structure TensorArrow where
  source : AdeleRing F K
  target : AdeleRing F K
  iso : TensorIso (adeleScalars F K) source target

namespace TensorArrow

variable {F K}

def multiplier (e : TensorArrow F K) : Kˣ := (adeleReconstruction _ _ e.iso).val

theorem smul_source (e : TensorArrow F K) : e.multiplier • e.source = e.target :=
  (adeleReconstruction _ _ e.iso).property

def chart (k : Kˣ) (a : AdeleRing F K) : TensorArrow F K :=
  ⟨a, k • a, (adeleReconstruction _ _).symm ⟨k, rfl⟩⟩

@[simp] theorem multiplier_chart (k : Kˣ) (a : AdeleRing F K) :
    (chart k a).multiplier = k :=
  congrArg Subtype.val ((adeleReconstruction a (k • a)).apply_symm_apply ⟨k, rfl⟩)

@[simp] theorem chart_multiplier (e : TensorArrow F K) : chart e.multiplier e.source = e := by
  rcases e with ⟨a, b, η⟩
  obtain ⟨⟨k, p⟩, rfl⟩ := (adeleReconstruction a b).symm.surjective η
  subst b
  exact congrArg (fun g => chart g a) (multiplier_chart k a)

variable (F K)

/-- The disjoint union indexes multipliers discretely, independently of any
topology on the field itself. -/
def coordinates : TensorArrow F K ≃ (Σ _ : Kˣ, AdeleRing F K) where
  toFun e := ⟨e.multiplier, e.source⟩
  invFun p := chart p.1 p.2
  left_inv := chart_multiplier
  right_inv := by
    rintro ⟨k, a⟩
    exact congrArg (fun g => Sigma.mk (β := fun _ : Kˣ => AdeleRing F K) g a)
      (multiplier_chart k a)

instance : TopologicalSpace (TensorArrow F K) :=
  TopologicalSpace.induced (coordinates F K) inferInstance

def presentation : TensorArrow F K ≃ₜ (Σ _ : Kˣ, AdeleRing F K) :=
  (coordinates F K).toHomeomorphOfIsInducing (.induced _)

variable {F K}

theorem isOpenEmbedding_chart (k : Kˣ) :
    IsOpenEmbedding (chart (F := F) k) :=
  (presentation F K).symm.isOpenEmbedding.comp (IsOpenEmbedding.sigmaMk (i := k))

private theorem local_of_chart (f : TensorArrow F K → AdeleRing F K)
    (h : ∀ k, IsLocalHomeomorph (f ∘ chart k)) : IsLocalHomeomorph f := by
  intro e
  have he : IsLocalHomeomorphOn (f ∘ chart e.multiplier) Set.univ :=
    (h _).isLocalHomeomorphOn
  exact he.of_comp_right (isOpenEmbedding_chart _).isLocalHomeomorph.isLocalHomeomorphOn e
    ⟨e.source, Set.mem_univ _, chart_multiplier e⟩

theorem source_etale : IsLocalHomeomorph (source (F := F) (K := K)) :=
  local_of_chart _ fun _ => (Homeomorph.refl _).isLocalHomeomorph

theorem target_etale : IsLocalHomeomorph (target (F := F) (K := K)) :=
  local_of_chart _ fun k => (Homeomorph.smul k).isLocalHomeomorph

theorem eventually_multiplier (e : TensorArrow F K) :
    ∀ᶠ d in 𝓝 e, d.multiplier = e.multiplier := by
  have ho := (isOpenEmbedding_chart (F := F) e.multiplier).isOpen_range
  filter_upwards [ho.mem_nhds ⟨e.source, chart_multiplier e⟩]
  rintro _ ⟨x, rfl⟩
  exact multiplier_chart _ _

private theorem continuous_of_source {Y : Type*} [TopologicalSpace Y] (f : Y → TensorArrow F K)
    (hs : Continuous (source ∘ f))
    (hl : ∀ x, ∀ᶠ y in 𝓝 x, (f y).multiplier = (f x).multiplier) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply ((isOpenEmbedding_chart (F := F) (f x).multiplier).continuous.comp hs).continuousAt.congr
  filter_upwards [hl x] with y hy
  change chart (f x).multiplier (f y).source = f y
  rw [← hy, chart_multiplier]

/-- The unit is the identity natural isomorphism. -/
def identity (a : AdeleRing F K) : TensorArrow F K :=
  ⟨a, a, ⟨Iso.refl _, ⟨rfl, fun _ _ _ => rfl⟩⟩⟩

theorem multiplier_identity (a : AdeleRing F K) : (identity a).multiplier = 1 := by
  apply congrArg Subtype.val (a₂ := (⟨1, one_smul Kˣ a⟩ : {k : Kˣ // k • a = a}))
  apply (adeleReconstruction a a).eq_symm_apply.mp
  exact Subtype.ext (Iso.ext (shift_one (adeleScalars F K) a).symm)

theorem continuous_identity : Continuous (identity (F := F) (K := K)) := by
  refine continuous_of_source identity ?_ ?_
  · exact continuous_id
  exact fun _ => Eventually.of_forall fun _ => (multiplier_identity _).trans
    (multiplier_identity _).symm

def inverse (e : TensorArrow F K) : TensorArrow F K :=
  ⟨e.target, e.source, ⟨e.iso.val.symm, e.iso.property.symm⟩⟩

theorem multiplier_inverse (e : TensorArrow F K) :
    e.inverse.multiplier = e.multiplier⁻¹ := by
  rcases e with ⟨a, b, η⟩
  obtain ⟨⟨k, p⟩, rfl⟩ := (adeleReconstruction a b).symm.surjective η
  have q : k⁻¹ • b = a := by rw [← p, inv_smul_smul]
  exact (congrArg Subtype.val ((adeleReconstruction b a).apply_symm_apply ⟨k⁻¹, q⟩)).trans
    (congrArg (fun g => g.val⁻¹) ((adeleReconstruction a b).apply_symm_apply ⟨k, p⟩)).symm

theorem continuous_inverse : Continuous (inverse (F := F) (K := K)) := by
  apply continuous_of_source _ target_etale.continuous
  intro e
  filter_upwards [eventually_multiplier e] with d hd
  rw [multiplier_inverse, multiplier_inverse, hd]

variable (F K) in
/-- Composable pairs have the subspace topology from the product of arrow spaces. -/
abbrev Composable :=
  {p : TensorArrow F K × TensorArrow F K // p.1.target = p.2.source}

def compose : Composable F K → TensorArrow F K
  | ⟨(⟨a, _, η⟩, ⟨_, c, θ⟩), rfl⟩ =>
    ⟨a, c, ⟨η.val ≪≫ θ.val, η.property.trans θ.property⟩⟩

theorem multiplier_compose (p : Composable F K) :
    (compose p).multiplier = p.val.2.multiplier * p.val.1.multiplier := by
  rcases p with ⟨⟨⟨a, b, η⟩, ⟨d, c, θ⟩⟩, h⟩
  change b = d at h
  subst d
  exact adeleReconstruction_comp η θ

theorem continuous_compose : Continuous (compose (F := F) (K := K)) := by
  have h₁ : Continuous (fun p : Composable F K => p.val.1) := continuous_subtypeVal.fst
  have h₂ : Continuous (fun p : Composable F K => p.val.2) := continuous_subtypeVal.snd
  apply continuous_of_source
  · have he : source ∘ (compose (F := F) (K := K)) = fun p => p.val.1.source := by
      apply funext
      rintro ⟨⟨⟨a, b, η⟩, ⟨d, c, θ⟩⟩, h⟩
      change b = d at h
      subst d
      rfl
    rw [he]
    exact source_etale.continuous.comp h₁
  · intro p
    filter_upwards [h₁.continuousAt.eventually (eventually_multiplier p.val.1),
      h₂.continuousAt.eventually (eventually_multiplier p.val.2)] with q e₁ e₂
    exact (multiplier_compose q).trans ((congrArg₂ (· * ·) e₂ e₁).trans
      (multiplier_compose p).symm)

end TensorArrow
end ArithmeticTensor.FunctionAdeles
