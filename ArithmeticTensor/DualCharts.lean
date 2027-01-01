module

public import ArithmeticTensor.LocalFrame

/-! # Local sections of the dual of a finite locally free sheaf -/

@[expose] public section

open Filter Topology CategoryTheory
open scoped TensorProduct
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}
  {E F : ESheaf B} {x y : X}

abbrev DualAt (E : ESheaf B) (x : X) := E.M x →ₗ[B.O x] B.O x

theorem LocalFrame.Valid.dual_expand {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : LocalFrame E ι} (h : L.Valid x) (l : DualAt E x) :
    ∑ i, l (L.vec i x) • L.coord i x = l := by
  apply LinearMap.ext
  intro m
  conv_rhs => rw [← h.expand m, map_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_comm]

namespace Dual

/-- A local family of covectors acts on local sections throughout a neighborhood. -/
def Good (E : ESheaf B) (s : ∀ x, DualAt E x) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ t, E.charts.good t y → B.charts.good (fun z => s z (t z)) y

variable {s t : ∀ x, DualAt E x}

theorem Good.congr (hs : Good E s x) (he : ∀ᶠ y in 𝓝 x, s y = t y) : Good E t x := by
  filter_upwards [hs, eventually_eventually_nhds.mpr he] with y hy hn
  intro a ha
  exact B.charts.congr (hy a ha) (hn.mono fun z hz => LinearMap.congr_fun hz _)

theorem Good.nearby (hs : Good E s x) : ∀ᶠ y in 𝓝 x, Good E s y :=
  eventually_eventually_nhds.mpr hs

theorem zero (E : ESheaf B) (x : X) : Good E (fun _ => 0) x :=
  Eventually.of_forall fun y _ _ => B.zero y

theorem Good.add (hs : Good E s x) (ht : Good E t x) : Good E (fun y => s y + t y) x :=
  (hs.and ht).mono fun _ h a ha => B.add (h.1 a ha) (h.2 a ha)

theorem Good.scale {c} (hc : B.charts.good c x) (hs : Good E s x) :
    Good E (fun y => c y • s y) x :=
  ((B.charts.nearby hc).and hs).mono fun _ h a ha => B.mul h.1 (h.2 a ha)

theorem Good.agree (hE : finiteLocallyFree B E) (hs : Good E s x) (ht : Good E t x)
    (h : s x = t x) : ∀ᶠ y in 𝓝 x, s y = t y := by
  obtain ⟨n, L, hl⟩ := LocalFrame.exists_at hE x
  have he : ∀ᶠ y in 𝓝 x, ∀ i, s y (L.vec i y) = t y (L.vec i y) := by
    apply eventually_all.mpr
    intro i
    have hi := hl.self_of_nhds.good i
    exact B.charts.agree (hs.self_of_nhds _ hi) (ht.self_of_nhds _ hi)
      (LinearMap.congr_fun h _)
  filter_upwards [hl, he] with y hy e
  exact (hy.dual_expand (s y)).symm.trans (by simp_rw [e]; exact hy.dual_expand (t y))

/-- Extend a covector by extending its values on a local frame. -/
theorem extend (hE : finiteLocallyFree B E) (l : DualAt E x) :
    ∃ s, Good E s x ∧ s x = l := by
  obtain ⟨n, L, hl⟩ := LocalFrame.exists_at hE x
  choose a ha he using fun i => B.charts.extend (l (L.vec i x))
  refine ⟨fun y => ∑ i, a i y • L.coord i y, ?_, ?_⟩
  · have hn : ∀ᶠ y in 𝓝 x, ∀ i, B.charts.good (a i) y :=
      eventually_all.mpr fun i => B.charts.nearby (ha i)
    filter_upwards [hl, hn] with y hy h
    intro t ht
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact LocalFrame.good_sum (E := unit B) (s := fun i z => a i z * L.coord i z (t z))
      Finset.univ fun i _ => B.mul (h i) (hy.read i ht)
  · simp_rw [he]
    exact hl.self_of_nhds.dual_expand l

def charts (hE : finiteLocallyFree B E) : Charts (DualAt E) :=
  ⟨Good E, Good.congr, Good.nearby, extend hE, Good.agree hE⟩

end Dual

end ArithmeticTensor.ESheaf
