module

public import ArithmeticTensor.CharacterLine
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Joint faithfulness on finite locally free sheaves

In a neighborhood of each point the frame identifies sections with
finite tuples of scalar sections, in both directions. An equivariant
map into such a sheaf is determined by its evaluated fibers. No
freeness condition is needed on its source.
-/

@[expose] public section

open CategoryTheory Filter Topology
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X]
  {R : Type} [CommSemiring R]

/-- The coordinates can be extended by zero outside their neighborhood.
They trivialize the underlying sheaf, with no requirement of equivariance. -/
def finiteLocallyFree (B : Scalars R G X) : ObjectProperty (ESheaf B) := fun E =>
  ∀ x : X, ∃ n : ℕ, ∃ c : ∀ y, E.M y →ₗ[B.O y] (Fin n → B.O y),
    ∀ᶠ y in 𝓝 x, Function.Bijective (c y) ∧
      ∀ s, E.charts.good s y ↔ ∀ i, B.charts.good (fun z => c z (s z) i) y

/-- The full subcategory V of page 2. -/
abbrev FiniteLocallyFree (B : Scalars R G X) := (finiteLocallyFree B).FullSubcategory

theorem finiteLocallyFree_unit (B : Scalars R G X) : finiteLocallyFree B (unit B) := by
  intro x
  let c (y : X) : B.O y →ₗ[B.O y] (Fin 1 → B.O y) :=
    { toFun := fun a _ => a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨1, c, Eventually.of_forall fun y => ⟨⟨?_, ?_⟩, fun s => ?_⟩⟩
  · exact fun _ _ h => congrFun h 0
  · exact fun f => ⟨f 0, funext fun i => congrArg f (Subsingleton.elim _ _)⟩
  · exact ⟨fun h _ => h, fun h => h 0⟩

/-- Scalar evaluation on any linear coordinate factors through the fiber. -/
theorem eval_coord_eq {B : Scalars R G X} {H : ESheaf B} {x : X}
    {m n : H.M x} (h : H.germ x m = H.germ x n) (l : H.M x →ₗ[B.O x] B.O x) :
    B.ev x (l m) = B.ev x (l n) := by
  let d : H.M x →ₛₗ[B.ev x] R :=
    { toFun := fun w => B.ev x (l w)
      map_add' := by intros; rw [map_add, map_add]
      map_smul' := by intros; rw [map_smul, smul_eq_mul, map_mul, smul_eq_mul] }
  exact (desc_germ d _).symm.trans ((congrArg (desc d) h).trans (desc_germ d _))

variable [ContinuousConstSMul G X]

theorem finiteLocallyFree_line (χ : G →* TropicalRealˣ) (X : Type u)
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    finiteLocallyFree _ (CharacterLine.line χ X) :=
  finiteLocallyFree_unit (ContinuousScalars.base TropicalReal G X)

variable [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]

private theorem scalar_ext {x : X} {s t : ∀ y : X, ContinuousScalars.stalk R y}
    (hs : ContinuousScalars.Good s x) (ht : ContinuousScalars.Good t x)
    (he : ∀ᶠ y in 𝓝 x, (s y).val.value = (t y).val.value) : s x = t x := by
  obtain ⟨f, _, hf⟩ := hs
  obtain ⟨g, _, hg⟩ := ht
  apply Subtype.ext
  rw [hf.self_of_nhds, hg.self_of_nhds]
  apply Germ.coe_eq.mpr
  filter_upwards [hf, hg, he] with y hy hz heq
  exact (congrArg Germ.value hy).symm.trans (heq.trans (congrArg Germ.value hz))

/-- Sections of a finite locally free sheaf that agree after evaluation on a
neighborhood have the same germ at its center. -/
theorem section_ext_of_eventually {H : ESheaf (ContinuousScalars.base R G X)}
    (hH : finiteLocallyFree _ H) {x : X} {s t : ∀ y, H.M y}
    (hs : H.charts.good s x) (ht : H.charts.good t x)
    (he : ∀ᶠ y in 𝓝 x, H.germ y (s y) = H.germ y (t y)) : s x = t x := by
  obtain ⟨n, c, hc⟩ := hH x
  obtain ⟨hbij, hgood⟩ := hc.self_of_nhds
  apply hbij.1
  funext i
  apply scalar_ext ((hgood _).mp hs i) ((hgood _).mp ht i)
  exact he.mono fun y h => eval_coord_eq h ((LinearMap.proj i).comp (c y))

theorem jointly_faithful {E H : ESheaf (ContinuousScalars.base R G X)}
    (hH : finiteLocallyFree _ H) {f g : E ⟶ H}
    (h : ∀ x, (omega _ x).map f = (omega _ x).map g) : f = g := by
  apply Hom.ext
  funext x
  apply LinearMap.ext
  intro m
  obtain ⟨s, hs, rfl⟩ := E.charts.extend m
  apply section_ext_of_eventually hH (f.good hs) (g.good hs)
  apply Eventually.of_forall
  intro y
  have he : fiberMap f y (E.germ y (s y)) = fiberMap g y (E.germ y (s y)) :=
    congrArg (fun t : (omega _ y).obj E ⟶ (omega _ y).obj H => t (E.germ y (s y))) (h y)
  rwa [fiberMap_germ, fiberMap_germ] at he

/-- Restriction to the finite locally free subcategory. -/
abbrev finiteFiber (B : Scalars R G X) (x : X) := (finiteLocallyFree B).ι ⋙ omega B x

theorem finiteFiber_jointly_faithful {E H : FiniteLocallyFree (ContinuousScalars.base R G X)}
    {f g : E ⟶ H} (h : ∀ x, (finiteFiber _ x).map f = (finiteFiber _ x).map g) : f = g :=
  ObjectProperty.hom_ext _ (jointly_faithful (f := f.hom) (g := g.hom) H.property h)

end ArithmeticTensor.ESheaf
