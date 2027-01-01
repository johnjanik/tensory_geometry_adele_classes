module

public import ArithmeticTensor.LocallyFree

/-!
# Local frames for sheaves of semimodules

A local frame records basis sections and their coordinate functionals.
Its identities need only hold in a neighborhood. This lets us work
with tensor products and duals without a global trivialization.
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

/-- The frame and its coordinates are extended arbitrarily off the chart. -/
structure LocalFrame (E : ESheaf B) (ι : Type) where
  vec (i : ι) (y : X) : E.M y
  coord (i : ι) (y : X) : E.M y →ₗ[B.O y] B.O y

namespace LocalFrame

variable {ι : Type} [Fintype ι] [DecidableEq ι] (L : LocalFrame E ι)

structure Valid (x : X) : Prop where
  good (i : ι) : E.charts.good (L.vec i) x
  read (i : ι) {s} : E.charts.good s x →
    B.charts.good (fun y => L.coord i y (s y)) x
  delta (i j : ι) : L.coord i x (L.vec j x) = if i = j then 1 else 0
  expand (m : E.M x) : ∑ i, L.coord i x m • L.vec i x = m

/-- A finite sum of sections is a section. -/
theorem good_sum {α : Type*} {s : α → ∀ y, E.M y} (u : Finset α)
    (h : ∀ i ∈ u, E.charts.good (s i) x) :
    E.charts.good (fun y => ∑ i ∈ u, s i y) x := by
  have ht := Finset.sum_induction s (fun t => E.charts.good t x)
    (fun _ _ => E.add) (E.zero x) h
  simpa only [← Finset.sum_apply] using ht

theorem exists_at (hE : finiteLocallyFree B E) (x : X) :
    ∃ n : ℕ, ∃ L : LocalFrame E (Fin n), ∀ᶠ y in 𝓝 x, L.Valid y := by
  classical
  obtain ⟨n, c, hc⟩ := hE x
  let e (i : Fin n) (y : X) : E.M y :=
    if h : Function.Bijective (c y) then
      (LinearEquiv.ofBijective (c y) h).symm (Pi.single i 1) else 0
  have he (y : X) (h : Function.Bijective (c y)) (j i : Fin n) :
      c y (e j y) i = if i = j then 1 else 0 := by
    rw [show e j y = _ from dite_eq_left h]
    have a : c y ((LinearEquiv.ofBijective (c y) h).symm (Pi.single j 1)) = Pi.single j 1 :=
      (LinearEquiv.ofBijective (c y) h).apply_symm_apply _
    rw [a, Pi.single_apply]
  let L : LocalFrame E (Fin n) := ⟨e, fun i y => (LinearMap.proj i).comp (c y)⟩
  refine ⟨n, L, ?_⟩
  filter_upwards [hc, eventually_eventually_nhds.mpr hc] with y hy hh
  refine ⟨?_, fun i _ hs => (hy.2 _).mp hs i, fun i j => he y hy.1 j i, ?_⟩
  · intro j
    apply (hy.2 (e j)).mpr
    intro i
    by_cases hij : i = j
    · exact B.charts.congr (B.one y) (hh.mono fun z hz => by simp [he z hz.1, hij])
    · exact B.charts.congr (B.zero y) (hh.mono fun z hz => by simp [he z hz.1, hij])
  · intro m
    apply hy.1.1
    funext i
    change c y (∑ j, c y m j • e j y) i = _
    simp [map_sum, map_smul, Finset.sum_apply, he y hy.1]

/-- Recognition of finite local freeness with any finite indexing type. -/
theorem of_frames
    (h : ∀ x, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (L : LocalFrame E ι),
      ∀ᶠ y in 𝓝 x, L.Valid y) : finiteLocallyFree B E := by
  intro x
  obtain ⟨ι, fi, de, L, hv⟩ := h x
  let e := Fintype.equivFin ι
  let c (y : X) := LinearMap.pi fun j => L.coord (e.symm j) y
  refine ⟨Fintype.card ι, c, ?_⟩
  filter_upwards [hv, eventually_eventually_nhds.mpr hv] with y hy hn
  refine ⟨⟨?_, ?_⟩, fun s => ⟨fun hs j => hy.read _ hs, ?_⟩⟩
  · intro a b hab
    have eq (i : ι) : L.coord i y a = L.coord i y b := by
      simpa [c] using congrFun hab (e i)
    exact (hy.expand a).symm.trans (by simp_rw [eq]; exact hy.expand b)
  · intro v
    refine ⟨∑ i, v (e i) • L.vec i y, ?_⟩
    funext j
    change L.coord (e.symm j) y _ = v j
    simp [map_sum, map_smul, hy.delta]
  · intro hs
    have hcoord (i : ι) : B.charts.good (fun z => L.coord i z (s z)) y := by
      simpa [c] using hs (e i)
    have hw (i : ι) : E.charts.good (fun z => L.coord i z (s z) • L.vec i z) y :=
      E.scale (hcoord i) (hy.good i)
    apply E.charts.congr (good_sum (s := fun i z => L.coord i z (s z) • L.vec i z)
      Finset.univ (fun i _ => hw i))
    exact hn.mono fun z hz => hz.expand _

end LocalFrame

end ArithmeticTensor.ESheaf
