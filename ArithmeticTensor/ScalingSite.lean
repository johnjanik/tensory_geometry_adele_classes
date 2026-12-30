module

public import ArithmeticTensor.ArithmeticFlat
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Sets.Opens

/-!
# The Scaling Site (page 4)

Use all opens of the half-line. An arrow carries its positive integer
multiplier, and an open cover consists of inclusions (multiplier one).
The empty open has the empty cover. Keeping the multiplier there therefore
makes no difference to the values of sheaves or points.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped NNReal
noncomputable section

namespace ArithmeticTensor.ScalingSite

abbrev Ray := ℝ≥0

def dil (n : ℕ+) (t : Ray) : Ray := (n : ℕ) * t

@[simp] theorem dil_one (t : Ray) : dil 1 t = t := by simp [dil]

theorem dil_mul (m n : ℕ+) (t : Ray) : dil (m * n) t = dil m (dil n t) := by
  simp [dil, mul_assoc]

theorem continuous_dil (n : ℕ+) : Continuous (dil n) :=
  continuous_const.mul continuous_id

structure Domain where
  opens : Opens Ray

def whole : Domain := ⟨⊤⟩

def meet (U V : Domain) : Domain := ⟨U.opens ⊓ V.opens⟩

def pre (n : ℕ+) (U : Domain) : Domain :=
  ⟨⟨dil n ⁻¹' (U.opens : Set Ray), U.opens.isOpen.preimage (continuous_dil n)⟩⟩

@[ext] structure Hom (U V : Domain) where
  n : ℕ+
  maps : ∀ t ∈ U.opens, dil n t ∈ V.opens

instance : SmallCategory Domain where
  Hom := Hom
  id U := ⟨1, fun t ht => by rwa [dil_one]⟩
  comp f g := ⟨g.n * f.n, fun t ht => by rw [dil_mul]; exact g.maps _ (f.maps _ ht)⟩
  id_comp f := Hom.ext (mul_one _)
  comp_id f := Hom.ext (one_mul _)
  assoc f g h := Hom.ext (mul_assoc _ _ _).symm

variable {U V W : Domain}

@[simp] theorem id_n (U : Domain) : (𝟙 U : U ⟶ U).n = 1 := rfl
@[simp] theorem comp_n (f : U ⟶ V) (g : V ⟶ W) : (f ≫ g).n = g.n * f.n := rfl

def inc (h : U.opens ≤ V.opens) : U ⟶ V :=
  ⟨1, fun t ht => by rw [dil_one]; exact h ht⟩

def up (U : Domain) : U ⟶ whole := inc le_top

def scale (n : ℕ+) : whole ⟶ whole := ⟨n, fun _ _ => trivial⟩

theorem factor (f : U ⟶ V) : f ≫ up V = up U ≫ scale f.n :=
  Hom.ext ((one_mul _).trans (mul_one _).symm)

/-- The covering sieves are exactly those containing an ordinary open cover. -/
def topology : GrothendieckTopology Domain where
  sieves U := {S | ∀ t ∈ U.opens, ∃ (V : Domain) (f : V ⟶ U), S f ∧ f.n = 1 ∧ t ∈ V.opens}
  top_mem' U t ht := ⟨U, 𝟙 _, trivial, rfl, ht⟩
  pullback_stable' {U W S} g h t ht := by
    obtain ⟨V, f, hf, h1, hv⟩ := h _ (g.maps _ ht)
    let D := meet W (pre g.n V)
    let k : D ⟶ W := inc inf_le_left
    let l : D ⟶ V := ⟨g.n, fun _ hx => hx.2⟩
    refine ⟨D, k, ?_, rfl, ht, hv⟩
    change S (k ≫ g)
    have e : k ≫ g = l ≫ f := by
      apply Hom.ext
      change g.n * 1 = f.n * g.n
      rw [h1, one_mul, mul_one]
    rw [e]
    exact S.downward_closed hf l
  transitive' {U S} h R hR t ht := by
    obtain ⟨V, f, hf, h1, hv⟩ := h _ ht
    obtain ⟨W, g, hg, h2, hw⟩ := hR hf _ hv
    exact ⟨W, g ≫ f, hg, by rw [comp_n, h1, h2, one_mul], hw⟩

abbrev SitePoint := GrothendieckTopology.Point.{0} topology
abbrev Sets := Sheaf topology Type

/-- Restriction to the full subcategory on the half-line. -/
def dilations : ArithmeticSite.Base ⥤ Domain where
  obj _ := whole
  map n := scale n
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

end ArithmeticTensor.ScalingSite
