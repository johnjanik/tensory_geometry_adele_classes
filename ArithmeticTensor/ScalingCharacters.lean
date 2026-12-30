module

public import ArithmeticTensor.ScalingConstants
public import ArithmeticTensor.ScalingReconstruction

/-!
# Scaling Site characters over the tropical base

A character fixing tropical constants is forced to be evaluation.
If two values are distinct, a constant separates them. Strict inequalities
persist on a neighborhood, where taking the tropical sum gives a germ
identity. Applying the character rules out the proposed separation.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite.Model

open SiteGeometry

variable (A : Model) {U : Domain}

abbrev scalarGerm (x : A.fiber.obj U) (s : functions U) : A.stalk scalars.obj :=
  germ A.point scalars.obj.obj (X := U) x s

/-- Shrinking to an ordinary open neighborhood leaves the germ unchanged. -/
theorem germ_of_local_eq (x : A.fiber.obj U) (s t : functions U)
    (V : Domain) (hx : (A.atLabel x).val ∈ V.opens)
    (h : ∀ y : U.opens, y.val ∈ V.opens → s.val y = t.val y) :
    A.scalarGerm x s = A.scalarGerm x t := by
  let W := meet U V
  let i : W ⟶ U := inc inf_le_left
  let z : A.fiber.obj W := ⟨x.val, x.property, hx⟩
  have he : A.fiber.map i z = x := Subtype.ext (ArithmeticSite.act_one A.H.cone x.val)
  have hs : pull i s = pull i t := by
    apply Subtype.ext
    funext y
    apply h (i.act y)
    change dil 1 y.val ∈ V.opens
    rw [dil_one]
    exact y.property.2
  have res (b : functions U) : A.scalarGerm z (pull i b) = A.scalarGerm x b :=
    (A.point.toPresheafFiber_w_apply i z scalars.obj.obj b).trans
      (congrArg (fun w : A.fiber.obj U => A.scalarGerm w b) he)
  exact (res s).symm.trans ((congrArg (A.scalarGerm z) hs).trans (res t))

theorem germ_add_constant (x : A.fiber.obj U) (s : functions U) (b : TropicalReal) :
    A.scalarGerm x (s + constant U b) = A.scalarGerm x s + A.scalarGerm x (constant U b) := by
  let P := A.point.sheafFiber (A := Type)
  let u := A.scalarGerm x s
  have h := Topos.Scalars.eval_add P u (𝟙 scalars.obj) (constantMap b)
  rw [P.map_id, types_id_apply] at h
  have nat (f : scalars.obj ⟶ scalars.obj) :
      P.map f u = A.scalarGerm x (f.hom.app (op U) s) :=
    A.point.toPresheafFiber_naturality_apply f.hom U x s
  rw [nat, nat] at h
  exact h

def FixesConstants (χ : A.stalk scalars.obj →+* TropicalReal) : Prop :=
  ∀ (U : Domain) (x : A.fiber.obj U) (b : TropicalReal), χ (A.scalarGerm x (constant U b)) = b

theorem character_fixes : A.FixesConstants A.character :=
  fun _ x b => A.character_germ x (constant _ b)

theorem character_unique (χ : A.stalk scalars.obj →+* TropicalReal) (hc : A.FixesConstants χ) :
    χ = A.character := by
  apply RingHom.ext
  intro a
  obtain ⟨U, x, s, rfl⟩ := A.point.toPresheafFiber_jointly_surjective (P := scalars.obj.obj) a
  change A.fiber.obj U at x
  change functions U at s
  change χ (A.scalarGerm x s) = A.character (A.scalarGerm x s)
  refine Eq.trans ?_ (A.character_germ x s).symm
  rcases lt_trichotomy (χ (A.scalarGerm x s)) (s.val (A.atLabel x)) with h | h | h
  · obtain ⟨b, hb, hs⟩ := between h
    obtain ⟨V, hv, he⟩ := near_lt (constant U b) s (A.atLabel x) hs
    have hg := A.germ_of_local_eq x (s + constant U b) s V hv
      (fun y hy => max_eq_left (he y hy).le)
    rw [germ_add_constant] at hg
    have hχ := congrArg χ hg
    rw [map_add, hc U x b] at hχ
    exact (hb.ne (hχ.symm.trans (max_eq_right hb.le))).elim
  · exact h
  · obtain ⟨b, hs, hb⟩ := between h
    obtain ⟨V, hv, he⟩ := near_lt s (constant U b) (A.atLabel x) hs
    have hg := A.germ_of_local_eq x (s + constant U b) (constant U b) V hv
      (fun y hy => max_eq_right (he y hy).le)
    rw [germ_add_constant] at hg
    have hχ := congrArg χ hg
    rw [map_add, hc U x b] at hχ
    exact (hb.ne (hχ.symm.trans (max_eq_left hb.le))).elim

theorem existsUnique_character :
    ∃! χ : A.stalk scalars.obj →+* TropicalReal, A.FixesConstants χ :=
  ⟨A.character, A.character_fixes, A.character_unique⟩

open Filter Topology

/-- A line of slope one and the constant with the same value give
different germs, even at the endpoint of the half-line. -/
theorem character_not_injective : ¬ Function.Injective A.character := by
  obtain ⟨u⟩ := (inferInstance : Nonempty A.H.Positive)
  let x := A.global u
  let s : functions whole :=
    ⟨fun t => affine 0 1 t.val, fun _ => ⟨whole, _, trivial, Chart.line 0 1, fun _ _ => rfl⟩⟩
  let b := s.val (A.atLabel x)
  intro hi
  have he : A.scalarGerm x s = A.scalarGerm x (constant whole b) :=
    hi ((A.character_germ x s).trans (A.character_germ x (constant whole b)).symm)
  obtain ⟨V, f, y, -, h⟩ := (A.point.toPresheafFiber_eq_iff' (P := scalars.obj.obj)
    whole x s (constant whole b)).mp he
  change pull f s = pull f (constant whole b) at h
  have hv (z : V.opens) : affine 0 1 (dil f.n z.val) = b :=
    congrArg (fun r : functions V => r.val z) h
  let t := A.atLabel (U := V) y
  have hn : (V.opens : Set Ray) ∈ 𝓝[>] t.val :=
    mem_nhdsWithin_of_mem_nhds (V.opens.isOpen.mem_nhds t.property)
  obtain ⟨r, hr, hlt⟩ := nonempty_of_mem (inter_mem hn self_mem_nhdsWithin)
  have eq := (hv t).trans (hv ⟨r, hr⟩).symm
  have hd : dil f.n t.val = dil f.n r := by
    apply NNReal.coe_injective
    simpa only [affine, MaxTropical.trop_inj_iff, WithBot.coe_eq_coe, Int.cast_one,
      one_mul, zero_add] using eq
  exact (show t.val < r from hlt).ne (mul_left_cancel₀ (Nat.cast_ne_zero.mpr f.n.ne_zero) hd)

end ArithmeticTensor.ScalingSite.Model
