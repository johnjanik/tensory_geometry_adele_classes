module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.Data.PNat.Basic

/-!
# Geometric points of the Arithmetic Site

Use the one-object site of the multiplicative monoid of positive integers,
with the topology in which only the maximal sieve covers. A functor on this
site is flat precisely when its action is nonempty, any two elements have
a common predecessor, and different multipliers act differently at each
element. The last criterion uses cancellation in the monoid.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ArithmeticSite

abbrev Base := SingleObj ℕ+
abbrev base : Base := SingleObj.star ℕ+
abbrev topology : GrothendieckTopology Base := ⊥
abbrev SitePoint := GrothendieckTopology.Point.{0} topology
abbrev Sets := Sheaf topology Type

variable (F : Base ⥤ Type)

abbrev act (n : ℕ+) (x : F.obj base) : F.obj base :=
  F.map (show base ⟶ base from n) x

@[simp] theorem act_one (x : F.obj base) : act F 1 x = x := by
  change F.map (𝟙 base) x = x
  rw [F.map_id, types_id_apply]

theorem act_mul (m n : ℕ+) (x : F.obj base) : act F (m * n) x = act F m (act F n x) :=
  F.map_comp_apply (show base ⟶ base from n) (show base ⟶ base from m) x

structure Flat : Prop where
  inhabited : Nonempty (F.obj base)
  common (x y : F.obj base) :
    ∃ (z : F.obj base) (m n : ℕ+), act F m z = x ∧ act F n z = y
  free (x : F.obj base) {m n : ℕ+} : act F m x = act F n x → m = n

/-- Extract all three arithmetic flatness conditions from the category of elements. -/
theorem flat_of_cofiltered [IsCofiltered F.Elements] : Flat F where
  inhabited := by
    obtain ⟨@⟨X, x⟩⟩ := IsCofiltered.nonempty (C := F.Elements)
    obtain rfl : X = base := Subsingleton.elim _ _
    exact ⟨x⟩
  common x y := by
    obtain ⟨@⟨U, z⟩, f, g, -⟩ := IsCofilteredOrEmpty.cone_objs
      (F.elementsMk base x) (F.elementsMk base y)
    obtain rfl : U = base := Subsingleton.elim _ _
    exact ⟨z, f.hom, g.hom, f.map_val, g.map_val⟩
  free x m n h := by
    let X := F.elementsMk base x
    let Y := F.elementsMk base (act F n x)
    let f : X ⟶ Y := Functor.Elements.homMk m h
    let g : X ⟶ Y := Functor.Elements.homMk n rfl
    obtain ⟨W, k, hk⟩ := IsCofilteredOrEmpty.cone_maps f g
    exact mul_right_cancel (show m * (k.hom : ℕ+) = n * (k.hom : ℕ+) from
      congrArg (fun e : W ⟶ Y => e.hom) hk)

theorem Flat.cofiltered {F : Base ⥤ Type} (h : Flat F) : IsCofiltered F.Elements where
  nonempty := h.inhabited.map (F.elementsMk base)
  cone_objs := by
    rintro @⟨X, x⟩ @⟨Y, y⟩
    obtain rfl : X = base := Subsingleton.elim _ _
    obtain rfl : Y = base := Subsingleton.elim _ _
    obtain ⟨z, m, n, hm, hn⟩ := h.common x y
    exact ⟨F.elementsMk base z, Functor.Elements.homMk m hm, Functor.Elements.homMk n hn, trivial⟩
  cone_maps := by
    rintro @⟨X, x⟩ @⟨Y, y⟩ f g
    obtain rfl : X = base := Subsingleton.elim _ _
    obtain rfl : Y = base := Subsingleton.elim _ _
    have he : f = g := Functor.Elements.hom_ext
      (h.free x (m := f.hom) (n := g.hom) (f.map_val.trans g.map_val.symm))
    exact ⟨_, 𝟙 _, by rw [he]⟩

theorem flat_iff : Flat F ↔ IsCofiltered F.Elements :=
  ⟨Flat.cofiltered, fun _ => flat_of_cofiltered F⟩

def ofFlat (h : Flat F) : SitePoint where
  fiber := F
  isCofiltered := h.cofiltered
  initiallySmall := initiallySmall_of_essentiallySmall _
  jointly_surjective {X} S hS x := by
    obtain rfl := GrothendieckTopology.bot_covering.mp hS
    exact ⟨X, 𝟙 X, trivial, x, by rw [F.map_id, types_id_apply]⟩

theorem pointFlat (p : SitePoint) : Flat p.fiber := flat_of_cofiltered _

/-- Multiplication by a fixed positive integer is also injective in the argument. -/
theorem Flat.injective {F : Base ⥤ Type} (h : Flat F) (m : ℕ+) :
    Function.Injective (act F m) := by
  intro x y e
  obtain ⟨z, a, b, rfl, rfl⟩ := h.common x y
  rw [← act_mul, ← act_mul] at e
  rw [mul_left_cancel (h.free z e)]

end ArithmeticTensor.ArithmeticSite
