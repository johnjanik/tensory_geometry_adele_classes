module

public import ArithmeticTensor.ArithmeticCone

/-!
# Rational coordinates on a flat action

Choose one element u as the coordinate 1. The equation n x = m u
determines the coordinate m/n of x. Freeness makes this well-defined
and the common predecessor condition gives a subgroup of the rationals
whose positive cone is exactly the original action.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ArithmeticSite

namespace Flat

variable {F : Base ⥤ Type} (h : Flat F) (u : F.obj base)

include h in
theorem fraction (x : F.obj base) :
    ∃ m n : ℕ+, act F n x = act F m u := by
  obtain ⟨z, m, n, hx, hu⟩ := h.common x u
  refine ⟨m, n, ?_⟩
  rw [← hx, ← hu, ← act_mul, ← act_mul, mul_comm]

def coord (x : F.obj base) : ℚ :=
  weight (h.fraction u x).choose / weight (h.fraction u x).choose_spec.choose

theorem coord_pos (x : F.obj base) : 0 < h.coord u x :=
  div_pos (weight_pos _) (weight_pos _)

theorem coord_eq (x : F.obj base) (m n : ℕ+) (e : act F n x = act F m u) :
    h.coord u x = weight m / weight n := by
  let a := (h.fraction u x).choose
  let b := (h.fraction u x).choose_spec.choose
  have hab : act F b x = act F a u := (h.fraction u x).choose_spec.choose_spec
  have hc : n * a = b * m := by
    apply h.free u
    rw [act_mul, act_mul, ← hab, ← e, ← act_mul, ← act_mul, mul_comm]
  apply (div_eq_div_iff (weight_ne b) (weight_ne n)).mpr
  rw [mul_comm (weight a), ← weight_mul, ← weight_mul, hc, mul_comm]

@[simp] theorem coord_base : h.coord u u = 1 := by
  rw [h.coord_eq u u 1 1 rfl, weight_one, div_one]

theorem coord_act (m : ℕ+) (x : F.obj base) :
    h.coord u (act F m x) = weight m * h.coord u x := by
  obtain ⟨a, b, hab⟩ := h.fraction u x
  have he : act F b (act F m x) = act F (m * a) u := by
    rw [← act_mul, mul_comm b, act_mul, hab, act_mul]
  rw [h.coord_eq u _ _ _ he, weight_mul, h.coord_eq u _ _ _ hab, mul_div_assoc]

theorem coord_injective : Function.Injective (h.coord u) := by
  intro x y e
  obtain ⟨z, m, n, rfl, rfl⟩ := h.common x y
  rw [coord_act, coord_act] at e
  rw [weight_injective (mul_right_cancel₀ (h.coord_pos u z).ne' e)]

/-- Integral multiples of elements of the action. The sum of two such
multiples is a multiple of a common predecessor. -/
def subgroup : AddSubgroup ℚ where
  carrier := {q | ∃ (x : F.obj base) (a : ℤ), q = a * h.coord u x}
  zero_mem' := ⟨u, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨x, a, rfl⟩
    exact ⟨x, -a, by rw [Int.cast_neg, neg_mul]⟩
  add_mem' := by
    rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩
    obtain ⟨z, m, n, rfl, rfl⟩ := h.common x y
    refine ⟨z, a * (m : ℕ) + b * (n : ℕ), ?_⟩
    simp only [coord_act, weight, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc]

theorem coord_mem (x : F.obj base) : h.coord u x ∈ h.subgroup u :=
  ⟨x, 1, by simp⟩

theorem subgroup_nonzero : Nontrivial (h.subgroup u) := by
  refine ⟨⟨⟨h.coord u u, h.coord_mem u u⟩, 0, fun he => ?_⟩⟩
  exact (h.coord_pos u u).ne' (congrArg Subtype.val he)

def model : RankGroup := { carrier := h.subgroup u, nonzero := h.subgroup_nonzero u }

def positive (x : F.obj base) : (h.model u).Positive :=
  ⟨h.coord u x, h.coord_mem u x, h.coord_pos u x⟩

theorem positive_bijective : Function.Bijective (h.positive u) := by
  constructor
  · exact fun _ _ e => h.coord_injective u (congrArg RankGroup.Positive.val e)
  · intro y
    obtain ⟨x, a, ha⟩ := show ∃ (x : F.obj base) (a : ℤ), y.val = a * h.coord u x from y.mem
    have hp : 0 < a := by
      have hpos := y.pos
      rw [ha] at hpos
      have := pos_of_mul_pos_left hpos (h.coord_pos u x).le
      exact_mod_cast this
    obtain ⟨m, hm⟩ := weight_of_pos hp
    refine ⟨act F m x, RankGroup.Positive.ext ?_⟩
    change h.coord u (act F m x) = y.val
    rw [coord_act, hm, ha]

def positiveEquiv : F.obj base ≃ (h.model u).Positive :=
  Equiv.ofBijective _ (h.positive_bijective u)

theorem positive_act (m : ℕ+) (x : F.obj base) :
    h.positiveEquiv u (act F m x) = (h.positiveEquiv u x).times m :=
  RankGroup.Positive.ext (h.coord_act u m x)

end Flat

end ArithmeticTensor.ArithmeticSite
