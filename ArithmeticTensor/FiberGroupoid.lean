module

public import ArithmeticTensor.Reconstruction

/-! # The equivalence of the action groupoid and the groupoid of evaluated fibers -/

@[expose] public section

open Filter Topology CategoryTheory
open scoped TensorProduct
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}
variable {E F H : ESheaf B} {x y z : X}

theorem IsTensor.trans {η : omega B x ≅ omega B y} {θ : omega B y ≅ omega B z}
    (h : IsTensor η) (d : IsTensor θ) : IsTensor (η ≪≫ θ) := by
  constructor
  · change component θ.hom _ (component η.hom _ (unitVec B x)) = unitVec B z
    rw [show component η.hom _ (unitVec B x) = unitVec B y from h.unit]
    exact d.unit
  · intro E F H β v w
    change component θ.hom _ (component η.hom _ (β.eval x v w)) =
      β.eval z (component θ.hom _ (component η.hom E v))
        (component θ.hom _ (component η.hom F w))
    rw [h.pair, d.pair]

theorem IsTensor.symm {η : omega B x ≅ omega B y} (h : IsTensor η) :
    IsTensor η.symm := by
  refine ⟨h.unit.symm, ?_⟩
  intro E F H β v w
  change (atFiber η H).symm (β.eval y v w) =
    β.eval x ((atFiber η E).symm v) ((atFiber η F).symm w)
  apply (atFiber η H).symm_apply_eq.mpr
  refine Eq.trans ?_ (h.pair β _ _).symm
  exact congrArg₂ (β.eval y · ·) ((atFiber η E).apply_symm_apply v).symm
    ((atFiber η F).apply_symm_apply w).symm

/-- The family of evaluated fibers, with tensor natural isomorphisms as arrows. -/
structure FiberPoint (B : Scalars R G X) where
  val : X

instance : Groupoid (FiberPoint B) where
  Hom x y := TensorIso B x.val y.val
  id _ := ⟨Iso.refl _, ⟨rfl, fun _ _ _ => rfl⟩⟩
  comp f g := ⟨f.val ≪≫ g.val, f.property.trans g.property⟩
  inv f := ⟨f.val.symm, f.property.symm⟩
  id_comp f := Subtype.ext (Iso.ext (Category.id_comp f.val.hom))
  comp_id f := Subtype.ext (Iso.ext (Category.comp_id f.val.hom))
  assoc f g h := Subtype.ext (Iso.ext (Category.assoc f.val.hom g.val.hom h.val.hom))
  inv_comp f := Subtype.ext (Iso.ext f.val.inv_hom_id)
  comp_inv f := Subtype.ext (Iso.ext f.val.hom_inv_id)

/-- Identities and composition here are identities and composition of natural
transformations. The object map retains the chosen representative. -/
def realize (B : Scalars R G X) : ActionCategory G X ⥤ FiberPoint B where
  obj x := ⟨x.back⟩
  map {x y} f := (⟨shiftIso B (x := x.back) (y := y.back) f.hom f.map_val,
    shift_isTensor B _ _⟩ : TensorIso B x.back y.back)
  map_id x := Subtype.ext (Iso.ext (shift_one B x.back))
  map_comp {x y z} f g := Subtype.ext (Iso.ext
    (shift_mul B (x := x.back) (y := y.back) (z := z.back) f.hom g.hom f.map_val g.map_val).symm)

instance (B : Scalars R G X) : (realize B).EssSurj where
  mem_essImage x := ⟨ActionCategory.objEquiv G X x.val, ⟨Iso.refl x⟩⟩

variable [ContinuousConstSMul G X] [Nontrivial R]

instance (B : Scalars R G X) : (realize B).Faithful where
  map_injective {x y} f g he := by
    apply Functor.Elements.hom_ext
    exact shift_injective (B := B) (x := x.back) (y := y.back) (g := f.hom) (k := g.hom)
      (p := f.map_val) (q := g.map_val) (congrArg Subtype.val he)

variable [NoZeroDivisors R] [T0Space X]

theorem realize_full (B : Scalars R G X) (idem : ∀ a : R, a + a = a) :
    (realize B).Full where
  map_surjective {x y} η := by
    change TensorIso B x.back y.back at η
    obtain ⟨k, hk⟩ := (reconstruction B idem x.back y.back).surjective η
    exact ⟨Functor.Elements.homMk k.val k.property, hk⟩

/-- The full abstract groupoid reconstruction with composition, page 3. -/
def reconstructionEquivalence (B : Scalars R G X) (idem : ∀ a : R, a + a = a) :
    ActionCategory G X ≌ FiberPoint B :=
  letI : (realize B).IsEquivalence := { full := realize_full B idem }
  (realize B).asEquivalence

end ArithmeticTensor.ESheaf
