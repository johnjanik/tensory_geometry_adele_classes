module

public import ArithmeticTensor.PointShift

/-!
# Internal bilinear maps and the general reconstruction theorem

Tensor compatibility is expressed intrinsically using the unit and all
internal bilinear maps. This formulation needs no choice of presentations
of tensor products in the topos.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v

namespace ArithmeticTensor.Topos

variable {C : Type v} [Category.{u} C] [HasFiniteLimits C] {O : Scalars C}
  {R : Type u} [CommSemiring R]

variable {M N H : SMod O}

/-- A bilinear morphism of internal semimodules. -/
structure Pairing (M N H : SMod O) where
  app (U : C) : (U ⟶ M.obj) →ₗ[(U ⟶ O.obj)] (U ⟶ N.obj) →ₗ[(U ⟶ O.obj)] (U ⟶ H.obj)
  pre {U V : C} (k : V ⟶ U) (a : U ⟶ M.obj) (b : U ⟶ N.obj) :
    k ≫ app U a b = app V (k ≫ a) (k ≫ b)

namespace Pairing

variable (β : Pairing M N H) (P : C ⥤ Type u) [PreservesFiniteLimits P]

def act (x : P.obj M.obj) (y : P.obj N.obj) : P.obj H.obj :=
  binary P (fun a b => β.app _ a b) x y

theorem act_map {U : C} (t : P.obj U) (a : U ⟶ M.obj) (b : U ⟶ N.obj) :
    β.act P (P.map a t) (P.map b t) = P.map (β.app U a b) t :=
  (map_binary P (fun x y => β.app _ x y) β.pre t a b).symm

def stalk : P.obj M.obj →ₗ[P.obj O.obj] P.obj N.obj →ₗ[P.obj O.obj] P.obj H.obj where
  toFun x :=
    { toFun := β.act P x
      map_add' y z := by
        obtain ⟨U, t, a, b, c, rfl, rfl, rfl⟩ := samples₃ P x y z
        rw [← SMod.eval_add, act_map, map_add, SMod.eval_add, act_map, act_map]
      map_smul' r y := by
        obtain ⟨U, t, a, b, c, rfl, rfl, rfl⟩ := samples₃ P x r y
        rw [← SMod.eval_smul, act_map, map_smul, SMod.eval_smul, act_map]
        rfl }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change β.act P (x + y) z = β.act P x z + β.act P y z
    obtain ⟨U, t, a, b, c, rfl, rfl, rfl⟩ := samples₃ P x y z
    rw [← SMod.eval_add, act_map, map_add, LinearMap.add_apply, SMod.eval_add, act_map, act_map]
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    change β.act P (r • x) y = r • β.act P x y
    obtain ⟨U, t, a, b, c, rfl, rfl, rfl⟩ := samples₃ P r x y
    rw [← SMod.eval_smul, act_map, map_smul, LinearMap.smul_apply, SMod.eval_smul, act_map]

open Point

def eval (p : Point O R) : p.fiber M →ₗ[R] p.fiber N →ₗ[R] p.fiber H :=
  desc (M := M) (p := p) {
    toFun := fun m => desc (M := N) (p := p) ((p.germ H).comp (β.stalk p.inv m))
    map_add' := fun m n => by
      apply fiber_ext
      intro a
      simp only [LinearMap.add_apply, desc_germ, LinearMap.comp_apply, map_add]
    map_smul' := fun r m => by
      apply fiber_ext
      intro a
      simp only [LinearMap.smul_apply, desc_germ, LinearMap.comp_apply, map_smul, map_smulₛₗ] }

variable {p q : Point O R}

theorem eval_germ (m : p.inv.obj M.obj) (n : p.inv.obj N.obj) :
    β.eval p (p.germ M m) (p.germ N n) = p.germ H (β.act p.inv m n) := by
  unfold eval
  rw [desc_germ]
  exact desc_germ _ _

theorem eval_transport (α : Arrow p q) (v : p.fiber M) (w : p.fiber N) :
    transport α H (β.eval p v w) = β.eval q (transport α M v) (transport α N w) := by
  have h : (β.eval p).compr₂ (transport α H) =
      ((β.eval q).comp (transport α M)).compl₂ (transport α N) := by
    apply fiber_ext
    intro m
    apply fiber_ext
    intro n
    change transport α H (β.eval p (p.germ M m) (p.germ N n)) =
      β.eval q (transport α M (p.germ M m)) (transport α N (p.germ N n))
    rw [eval_germ, transport_germ, transport_germ, transport_germ, eval_germ]
    obtain ⟨U, t, a, b, rfl, rfl⟩ := samples₂ p.inv m n
    simp only [act_map, α.val.hom.naturality_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun h v) w

end Pairing

namespace Point

variable {p q : Point O R}

/-- Preservation of the unit and of every internal bilinear operation. -/
structure IsTensor (η : p.omega ≅ q.omega) : Prop where
  unit : Unital η
  pair : ∀ {M N H : SMod O} (β : Pairing M N H) (v : p.fiber M) (w : p.fiber N),
    component η.hom H (β.eval p v w) =
      β.eval q (component η.hom M v) (component η.hom N w)

abbrev TensorIso (p q : Point O R) := {η : p.omega ≅ q.omega // IsTensor η}

theorem shift_isTensor (α : Arrow p q) : IsTensor (shiftIso α) :=
  ⟨shift_unital α, fun β v w => β.eval_transport α v w⟩

variable [Nontrivial R] [NoZeroDivisors R] (idem : ∀ a : R, a + a = a)

include idem in
theorem isTensor_iff_unital (η : p.omega ≅ q.omega) : IsTensor η ↔ Unital η := by
  refine ⟨IsTensor.unit, fun h => ?_⟩
  rw [← shift_reconstruct idem h]
  exact shift_isTensor _

/-- Page 5 for arbitrary semiringed topoi. It suffices that C have finite
limits and the two inverse images be left exact left adjoints to sets. -/
def reconstruction (p q : Point O R) (idem : ∀ a : R, a + a = a) :
    TensorIso p q ≃ Arrow p q where
  toFun η := reconstruct idem η.property.unit
  invFun α := ⟨shiftIso α, shift_isTensor α⟩
  left_inv η := Subtype.ext (shift_reconstruct idem η.property.unit)
  right_inv := reconstruct_shift idem

theorem reconstruction_germ (η : TensorIso p q) (M : SMod O) (t : p.inv.obj M.obj) :
    component η.val.hom M (p.germ M t) =
      q.germ M (((reconstruction p q idem) η).val.hom.app M.obj t) :=
  recover_germ η.property.unit idem M t

theorem reconstruction_symm_germ (α : Arrow p q) (M : SMod O) (t : p.inv.obj M.obj) :
    component ((reconstruction p q idem).symm α).val.hom M (p.germ M t) =
      q.germ M (α.val.hom.app M.obj t) :=
  transport_germ α _

end Point
end ArithmeticTensor.Topos
