module

public import ArithmeticTensor.ArithmeticCoordinates

/-!
# Morphisms of positive cone functors

An equivariant map on positive cones has a single positive rational
ratio. It extends uniquely to a strictly order-preserving additive map
on the whole groups, including the negative elements.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ArithmeticSite

namespace RankGroup

variable {H K L : RankGroup}

def Positive.elem (x : H.Positive) : H.carrier := ⟨x.val, x.mem⟩

theorem Positive.elem_pos (x : H.Positive) : 0 < x.elem := x.pos

@[ext] structure Hom (H K : RankGroup) where
  hom : H.carrier →+ K.carrier
  strict : StrictMono hom

instance : Category RankGroup where
  Hom := Hom
  id _ := ⟨AddMonoidHom.id _, strictMono_id⟩
  comp f g := ⟨g.hom.comp f.hom, g.strict.comp f.strict⟩

def Hom.onCone (f : H ⟶ K) (x : H.Positive) : K.Positive :=
  ⟨f.hom x.elem, (f.hom x.elem).property, show (0 : K.carrier) < f.hom x.elem by
    rw [← map_zero f.hom]
    exact f.strict x.elem_pos⟩

theorem Positive.elem_times (m : ℕ+) (x : H.Positive) :
    (x.times m).elem = (m : ℕ) • x.elem := by
  apply Subtype.ext
  rw [AddSubgroup.coe_nsmul, nsmul_eq_mul]
  rfl

theorem Hom.onCone_times (f : H ⟶ K) (m : ℕ+) (x : H.Positive) :
    f.onCone (x.times m) = (f.onCone x).times m := by
  apply Positive.ext
  change (f.hom (x.times m).elem : ℚ) = weight m * (f.hom x.elem : ℚ)
  rw [Positive.elem_times, map_nsmul, AddSubgroup.coe_nsmul, nsmul_eq_mul]
  rfl

def coneMap (f : H ⟶ K) : H.cone ⟶ K.cone where
  app _ := ↾(f.onCone)
  naturality _ _ n := by
    apply ConcreteCategory.hom_ext
    intro x
    exact f.onCone_times n x

theorem coneMap_injective : Function.Injective (coneMap (H := H) (K := K)) := by
  intro f g e
  apply Hom.ext
  apply AddMonoidHom.ext
  intro x
  have he (y : H.Positive) : f.hom y.elem = g.hom y.elem := by
    apply Subtype.ext
    exact congrArg (fun η : H.cone ⟶ K.cone => Positive.val (η.app base y)) e
  rcases lt_trichotomy 0 x with hx | hx | hx
  · exact he ⟨x, x.property, hx⟩
  · rw [← hx, map_zero, map_zero]
  · have hn : f.hom (-x) = g.hom (-x) := he ⟨-x, (-x).property, neg_pos.mpr hx⟩
    rwa [map_neg, map_neg, neg_inj] at hn

def image (η : H.cone ⟶ K.cone) (x : H.Positive) : K.Positive :=
  η.app base x

theorem image_times (η : H.cone ⟶ K.cone) (m : ℕ+) (x : H.Positive) :
    image η (x.times m) = (image η x).times m :=
  η.naturality_apply (show base ⟶ base from m) x

theorem image_ratio (η : H.cone ⟶ K.cone) (x u : H.Positive) :
    (image η x).val / x.val = (image η u).val / u.val := by
  obtain ⟨z, m, n, rfl, rfl⟩ := x.common u
  rw [image_times, image_times, Positive.times_val, Positive.times_val, Positive.times_val,
    Positive.times_val, mul_div_mul_left _ _ (weight_ne m), mul_div_mul_left _ _ (weight_ne n)]

theorem coneMap_surjective : Function.Surjective (coneMap (H := H) (K := K)) := by
  intro η
  obtain ⟨u⟩ := (inferInstance : Nonempty H.Positive)
  let r := (image η u).val / u.val
  have hr : 0 < r := div_pos (image η u).pos u.pos
  have hmul (x : H.Positive) : r * x.val = (image η x).val :=
    (div_eq_iff x.pos.ne').mp (image_ratio η x u) |>.symm
  have hmem (x : H.carrier) : r * (x : ℚ) ∈ K.carrier := by
    rcases lt_trichotomy 0 x with hx | hx | hx
    · exact (hmul ⟨x, x.property, hx⟩).symm ▸ (image η ⟨x, x.property, hx⟩).mem
    · rw [← hx, AddSubgroup.coe_zero, mul_zero]
      exact K.carrier.zero_mem
    · have he : r * ((-x : H.carrier) : ℚ) ∈ K.carrier :=
        (hmul ⟨-x, (-x).property, neg_pos.mpr hx⟩).symm ▸
          (image η ⟨-x, (-x).property, neg_pos.mpr hx⟩).mem
      rwa [AddSubgroup.coe_neg, mul_neg, K.carrier.neg_mem_iff] at he
  let f : H.carrier →+ K.carrier :=
    AddMonoidHom.mk' (fun x => ⟨r * (x : ℚ), hmem x⟩)
      (fun x y => Subtype.ext (mul_add r (x : ℚ) (y : ℚ)))
  have hf : StrictMono f := fun x y hxy =>
    mul_lt_mul_of_pos_left (show (x : ℚ) < (y : ℚ) from hxy) hr
  refine ⟨⟨f, hf⟩, ?_⟩
  apply NatTrans.ext
  funext X
  obtain rfl : X = base := Subsingleton.elim _ _
  apply ConcreteCategory.hom_ext
  intro x
  exact Positive.ext (hmul x)

/-- All transformations, including the noninvertible ones. -/
def coneHomEquiv (H K : RankGroup) : (H ⟶ K) ≃ (H.cone ⟶ K.cone) :=
  Equiv.ofBijective coneMap ⟨coneMap_injective, coneMap_surjective⟩

def toOrderIso (e : H ≅ K) : H.carrier ≃+o K.carrier where
  toFun := e.hom.hom
  invFun := e.inv.hom
  left_inv x := congrArg (fun f : H ⟶ H => f.hom x) e.hom_inv_id
  right_inv x := congrArg (fun f : K ⟶ K => f.hom x) e.inv_hom_id
  map_add' := map_add e.hom.hom
  map_le_map_iff' := e.hom.strict.le_iff_le

def ofOrderIso (e : H.carrier ≃+o K.carrier) : H ≅ K where
  hom := ⟨e.toAddEquiv.toAddMonoidHom, e.strictMono⟩
  inv := ⟨e.symm.toAddEquiv.toAddMonoidHom, e.symm.strictMono⟩
  hom_inv_id := Hom.ext (AddMonoidHom.ext e.symm_apply_apply)
  inv_hom_id := Hom.ext (AddMonoidHom.ext e.apply_symm_apply)

def orderIsoEquiv (H K : RankGroup) : (H.carrier ≃+o K.carrier) ≃ (H ≅ K) where
  toFun := ofOrderIso
  invFun := toOrderIso
  left_inv _ := OrderAddMonoidIso.ext (fun _ => rfl)
  right_inv _ := Iso.ext (Hom.ext (AddMonoidHom.ext (fun _ => rfl)))

end RankGroup
end ArithmeticTensor.ArithmeticSite
