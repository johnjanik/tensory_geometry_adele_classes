module

public import ArithmeticTensor.FiberDescent
public import ArithmeticTensor.LocalFrame

/-!
# Continuity of evaluated tensors in local coordinates

A fiberwise family on a finite locally free sheaf is locally represented
by sections exactly when its scalar coordinates are continuous. The test
is intrinsic, so it can be made in any valid local frame.
-/

@[expose] public section

open Filter Topology CategoryTheory
open scoped TensorProduct
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}
  {E F : ESheaf B} {x y : X}

namespace LocalFrame

variable {ι : Type} (L : LocalFrame E ι)

def fiberCoord (i : ι) (x : X) : E.fiber x →ₗ[R] R :=
  desc (E := E) (x := x)
    { toFun := fun m => B.ev x (L.coord i x m)
      map_add' := by intros; rw [map_add, map_add]
      map_smul' := by intros; rw [map_smul, smul_eq_mul, map_mul, smul_eq_mul] }

theorem fiberCoord_germ (i : ι) (m : E.M x) :
    L.fiberCoord i x (E.germ x m) = B.ev x (L.coord i x m) := by
  rw [fiberCoord, desc_germ]
  rfl

variable [Fintype ι] [DecidableEq ι] {L}

theorem Valid.fiber_expand (h : L.Valid x) (v : E.fiber x) :
    ∑ i, L.fiberCoord i x v • E.germ x (L.vec i x) = v := by
  let A := ∑ i, (L.fiberCoord i x).smulRight (E.germ x (L.vec i x))
  have e : A = LinearMap.id := by
    apply fiber_ext
    intro m
    rw [LinearMap.id_apply]
    conv_rhs => rw [← h.expand m, map_sum]
    simp only [A, LinearMap.sum_apply, LinearMap.smulRight_apply, fiberCoord_germ, map_smulₛₗ]
  simpa only [A, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.id_apply] using
    LinearMap.congr_fun e v

end LocalFrame

variable [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]

theorem continuousAt_value {s : ∀ y : X, ContinuousScalars.stalk R y}
    (h : ContinuousScalars.Good s x) : ContinuousAt (fun y => (s y).val.value) x := by
  obtain ⟨f, hf, he⟩ := h
  exact hf.self_of_nhds.congr_of_eventuallyEq
    (he.mono fun y hy => congrArg Germ.value hy)

private theorem local_scalar {f : X → R} (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) :
    ∃ s : ∀ y : X, ContinuousScalars.stalk R y, ContinuousScalars.Good s x ∧
      ∀ᶠ y in 𝓝 x, (s y).val.value = f y := by
  obtain ⟨s, hs, he⟩ := ContinuousScalars.extend
    (show ContinuousScalars.stalk R x from ⟨↑f, f, hf, rfl⟩)
  refine ⟨s, hs, ?_⟩
  obtain ⟨g, _, hg⟩ := hs
  have hgf : g =ᶠ[𝓝 x] f := Germ.coe_eq.mp (hg.self_of_nhds.symm.trans (congrArg Subtype.val he))
  filter_upwards [hg, hgf] with y hy hy'
  exact (congrArg Germ.value hy).trans hy'

variable [ContinuousConstSMul G X] {H : ESheaf (ContinuousScalars.base R G X)}

/-- Continuity at each point in every frame defined around that point. -/
def ContinuousInFrames (H : ESheaf (ContinuousScalars.base R G X)) (v : ∀ x, H.fiber x) : Prop :=
  ∀ (x : X) {n : ℕ} (L : LocalFrame H (Fin n)), (∀ᶠ y in 𝓝 x, L.Valid y) →
    ∀ i, ContinuousAt (fun y => L.fiberCoord i y (v y)) x

theorem fiberSection_iff_continuous (hH : finiteLocallyFree _ H) (v : ∀ x, H.fiber x) :
    H.FiberSection v ↔ H.ContinuousInFrames v := by
  constructor
  · intro hv x n L hl i
    obtain ⟨s, hs, he⟩ := hv x
    have hc := continuousAt_value (hl.self_of_nhds.read i hs)
    apply hc.congr_of_eventuallyEq
    filter_upwards [he] with y hy
    rw [← hy, LocalFrame.fiberCoord_germ]
    rfl
  · intro hc x
    obtain ⟨n, L, hl⟩ := LocalFrame.exists_at hH x
    let c (i : Fin n) (y : X) := L.fiberCoord i y (v y)
    have hn (i : Fin n) : ∀ᶠ y in 𝓝 x, ContinuousAt (c i) y :=
      (eventually_eventually_nhds.mpr hl).mono fun y hy => hc y L hy i
    choose a ha he using fun i => local_scalar (hn i)
    let s (i : Fin n) (y : X) :=
      (show (ContinuousScalars.base R G X).O y from a i y) • L.vec i y
    refine ⟨fun y => ∑ i, s i y, LocalFrame.good_sum (s := s) Finset.univ
      (fun i _ => H.scale (ha i) (hl.self_of_nhds.good i)), ?_⟩
    filter_upwards [hl, eventually_all.mpr he] with y hy hv
    rw [map_sum]
    refine Eq.trans ?_ (hy.fiber_expand (v y))
    apply Finset.sum_congr rfl
    intro i _
    exact (map_smulₛₗ (H.germ y) (a i y) (L.vec i y)).trans
      (congrArg (· • H.germ y (L.vec i y)) (hv i))

theorem continuous_descends_iff (hH : finiteLocallyFree _ H) (v : ∀ x, H.fiber x) :
    (∃! t : unit _ ⟶ H, ∀ x, marked t x = v x) ↔ H.ContinuousInFrames v ∧ H.FiberInvariant v := by
  rw [fiber_descends_iff hH, fiberSection_iff_continuous hH]

end ArithmeticTensor.ESheaf
