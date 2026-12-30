module

public import ArithmeticTensor.PointRecover

/-! # Scalar-compatible changes of point and their action on evaluated fibers -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v

namespace ArithmeticTensor.Topos

variable {C : Type v} [Category.{u} C] [HasFiniteLimits C] {O : Scalars C}
  {R : Type u} [CommSemiring R]

namespace Point

variable {p q s : Point O R} {M : SMod O}
  {V : Type u} [AddCommMonoid V] [Module R V]

/-- The right side of the comparison on page 5. The isomorphism acts on
all of C, including objects without any algebraic structure. -/
abbrev Arrow (p q : Point O R) :=
  {α : p.inv ≅ q.inv // ∀ a, q.χ (α.hom.app O.obj a) = p.χ a}

def identity (p : Point O R) : Arrow p p := ⟨Iso.refl _, fun _ => rfl⟩

def reverse (α : Arrow p q) : Arrow q p :=
  ⟨α.val.symm, fun a => by
    rw [← α.property, Iso.symm_hom]
    exact congrArg q.χ ((α.val.app O.obj).inv_hom_id_apply a)⟩

def compose (α : Arrow p q) (β : Arrow q s) : Arrow p s :=
  ⟨α.val ≪≫ β.val, fun a => (β.property _).trans (α.property a)⟩

def transport (α : Arrow p q) (M : SMod O) : p.fiber M →ₗ[R] q.fiber M :=
  desc (p := p) (M := M) {
    toFun := fun a => q.germ M (α.val.hom.app M.obj a)
    map_add' := by
      intro a b
      obtain ⟨U, t, x, y, rfl, rfl⟩ := samples₂ p.inv a b
      rw [← SMod.eval_add, α.val.hom.naturality_apply, SMod.eval_add, map_add,
        α.val.hom.naturality_apply, α.val.hom.naturality_apply]
    map_smul' := by
      intro r a
      obtain ⟨U, t, x, y, rfl, rfl⟩ := samples₂ p.inv r a
      rw [← SMod.eval_smul, α.val.hom.naturality_apply, SMod.eval_smul, map_smulₛₗ,
        ← α.val.hom.naturality_apply x, α.property, α.val.hom.naturality_apply y] }

@[simp] theorem transport_germ (α : Arrow p q) (a : p.inv.obj M.obj) :
    transport α M (p.germ M a) = q.germ M (α.val.hom.app M.obj a) := by
  unfold transport
  rw [desc_germ]
  rfl

def shift (α : Arrow p q) : p.omega ⟶ q.omega where
  app M := SemimoduleCat.ofHom (transport α M)
  naturality {M N} f := by
    apply SemimoduleCat.hom_ext
    change (transport α N).comp (p.fiberMap f) = (q.fiberMap f).comp (transport α M)
    apply fiber_ext
    intro m
    simp only [LinearMap.comp_apply, fiberMap_germ, transport_germ, α.val.hom.naturality_apply]

theorem shift_id (p : Point O R) : shift (identity p) = 𝟙 p.omega := by
  apply NatTrans.ext
  funext M
  apply SemimoduleCat.hom_ext
  change transport (identity p) M = LinearMap.id
  apply fiber_ext
  intro m
  exact transport_germ _ _

theorem shift_comp (α : Arrow p q) (β : Arrow q s) :
    shift α ≫ shift β = shift (compose α β) := by
  apply NatTrans.ext
  funext M
  apply SemimoduleCat.hom_ext
  change (transport β M).comp (transport α M) = transport (compose α β) M
  apply fiber_ext
  intro m
  simp only [LinearMap.comp_apply, transport_germ]
  rfl

def shiftIso (α : Arrow p q) : p.omega ≅ q.omega where
  hom := shift α
  inv := shift (reverse α)
  hom_inv_id := by
    rw [shift_comp, ← shift_id]
    exact congrArg shift (Subtype.ext (Iso.ext α.val.hom_inv_id))
  inv_hom_id := by
    rw [shift_comp, ← shift_id]
    exact congrArg shift (Subtype.ext (Iso.ext α.val.inv_hom_id))

theorem shift_unital (α : Arrow p q) : Unital (shiftIso α) := by
  have he : α.val.hom.app O.obj (1 : p.inv.obj O.obj) = 1 := by
    have h := α.val.hom.naturality_apply (1 : O.obj ⟶ O.obj) (1 : p.inv.obj O.obj)
    rwa [Scalars.eval_one, Scalars.eval_one] at h
  change transport α (unit O) (p.germ (unit O) (1 : p.inv.obj O.obj)) = _
  exact (transport_germ α _).trans (congrArg (q.germ (unit O)) he)

theorem probe_shift (α : Arrow p q) {X : C} (f : q.inv.obj X → V) (t : p.inv.obj X) :
    probe (shift α) X f t = f (α.val.hom.app X t) := by
  change q.evaluate V (transport α (q.star V)
    (p.germ (q.star V) (p.inv.map ((q.read V X).symm f) t))) = _
  rw [transport_germ, α.val.hom.naturality_apply, evaluate_germ, Equiv.apply_symm_apply]

theorem shift_injective [Nontrivial R] : Function.Injective (shift (p := p) (q := q)) := by
  intro α β e
  apply Subtype.ext
  apply Iso.ext
  ext X t
  apply label_injective R
  exact (probe_shift α (label R) t).symm.trans
    ((congrArg (fun θ => probe θ X (label R) t) e).trans (probe_shift β (label R) t))

variable [Nontrivial R] [NoZeroDivisors R] (idem : ∀ a : R, a + a = a)

def reconstruct (idem : ∀ a : R, a + a = a) {η : p.omega ≅ q.omega} (h : Unital η) :
    Arrow p q :=
  ⟨recoverIso h idem, recover_char h idem⟩

theorem shift_reconstruct {η : p.omega ≅ q.omega} (h : Unital η) :
    shiftIso (reconstruct idem h) = η := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  apply SemimoduleCat.hom_ext
  change transport (reconstruct idem h) M = component η.hom M
  apply fiber_ext
  intro m
  rw [transport_germ]
  exact (recover_germ h idem M m).symm

theorem reconstruct_shift (α : Arrow p q) :
    reconstruct idem (shift_unital α) = α :=
  shift_injective (congrArg Iso.hom (shift_reconstruct idem (shift_unital α)))

/-- In fact the unit square alone suffices for isomorphisms. -/
def unitalReconstruction (p q : Point O R) (idem : ∀ a : R, a + a = a) :
    {η : p.omega ≅ q.omega // Unital η} ≃ Arrow p q where
  toFun η := reconstruct idem η.property
  invFun α := ⟨shiftIso α, shift_unital α⟩
  left_inv η := Subtype.ext (shift_reconstruct idem η.property)
  right_inv := reconstruct_shift idem

end Point
end ArithmeticTensor.Topos
