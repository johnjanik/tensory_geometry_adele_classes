module

public import ArithmeticTensor.ArithmeticInverseImage
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Algebra.Ring.Subsemiring.Basic

/-! # The Frobenius action and the internal structure semiring ℤ_max -/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ArithmeticSite

open MaxTropical Opposite
open scoped ArithmeticTensor

section
variable {A B : Type} [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
    [AddCommGroup B] [LinearOrder B] [IsOrderedAddMonoid B]

/-- Extend an ordered additive homomorphism across minus infinity. -/
def maxMap (f : A →+ B) (hf : Monotone f) : MaxPlus A →+* MaxPlus B where
  toFun x := trop (WithBot.map f (untrop x))
  map_zero' := rfl
  map_one' := by
    change trop (WithBot.map f ((0 : A) : WithBot A)) = _
    rw [WithBot.map_coe, map_zero]
    rfl
  map_add' x y := by rw [untrop_add, hf.withBot_map.map_max, trop_max]
  map_mul' x y := by rw [untrop_mul, WithBot.map_add, trop_add]

omit [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A] in
theorem maxCases (x : MaxPlus A) : x = 0 ∨ ∃ a : A, x = trop (a : WithBot A) := by
  obtain ⟨t, rfl⟩ := (tropEquiv (R := WithBot A)).surjective x
  cases t using WithBot.recBotCoe with
  | bot => exact Or.inl rfl
  | coe a => exact Or.inr ⟨a, rfl⟩

theorem maxMap_finite (f : A →+ B) (hf : Monotone f) (a : A) :
    maxMap f hf (trop (a : WithBot A)) = trop (f a : WithBot B) := rfl

end

/-- The endomorphism c ↦ n c on finite tropical integers. -/
def frobenius (n : ℕ+) : MaxPlus ℤ →+* MaxPlus ℤ :=
  maxMap (AddMonoidHom.mk' (fun a : ℤ => (n : ℕ) * a) (fun a b => mul_add _ a b))
    (fun _ _ h => mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _))

theorem frobenius_finite (n : ℕ+) (a : ℤ) :
    frobenius n (trop (a : WithBot ℤ)) = trop (((n : ℕ) * a : ℤ) : WithBot ℤ) := rfl

@[simp] theorem frobenius_one (a : MaxPlus ℤ) : frobenius 1 a = a := by
  rcases maxCases a with rfl | ⟨k, rfl⟩
  · exact map_zero _
  · simp [frobenius_finite]

theorem frobenius_mul (m n : ℕ+) (a : MaxPlus ℤ) :
    frobenius (m * n) a = frobenius m (frobenius n a) := by
  rcases maxCases a with rfl | ⟨k, rfl⟩
  · simp only [map_zero]
  · simp only [frobenius_finite, PNat.mul_coe, Nat.cast_mul, mul_assoc]

def integers : Baseᵒᵖ ⥤ Type where
  obj _ := MaxPlus ℤ
  map f := ↾(frobenius f.unop)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    exact frobenius_one
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    exact (congrArg (fun n => frobenius n a) (mul_comm (show ℕ+ from f.unop)
      (show ℕ+ from g.unop))).trans (frobenius_mul g.unop f.unop a)

def structureSheaf : Sets := ⟨integers, Presheaf.isSheaf_bot _⟩

/-- Equivariant sections over an arbitrary sheaf form a pointwise subsemiring. -/
def sections (U : Sets) : Subsemiring (∀ X, U.obj.obj X → MaxPlus ℤ) where
  carrier := {s | ∀ {X Y} (f : X ⟶ Y) (x : U.obj.obj X),
    s Y (U.obj.map f x) = frobenius f.unop (s X x)}
  zero_mem' := fun _ _ => (map_zero _).symm
  one_mem' := fun _ _ => (map_one _).symm
  add_mem' {s t} hs ht := by
    intro X Y f x
    exact (congrArg₂ (· + ·) (hs f x) (ht f x)).trans (map_add _ _ _).symm
  mul_mem' {s t} hs ht := by
    intro X Y f x
    exact (congrArg₂ (· * ·) (hs f x) (ht f x)).trans (map_mul _ _ _).symm

def sectionsEquiv (U : Sets) : (U ⟶ structureSheaf) ≃ sections U where
  toFun g := ⟨fun X x => g.hom.app X x, fun f x => g.hom.naturality_apply f x⟩
  invFun s := ObjectProperty.homMk {
    app := fun X => ↾(s.val X)
    naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ (s.property f) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The arithmetic structure sheaf, as an internal commutative semiring
in the sense of the general reconstruction theorem. -/
def scalars : Topos.Scalars Sets where
  obj := structureSheaf
  ring U := (sectionsEquiv U).commSemiring
  pre_zero _ := rfl
  pre_one _ := rfl
  pre_add _ _ _ := rfl
  pre_mul _ _ _ := rfl

/-- On a representable, evaluation at its identity is a semiring isomorphism. -/
def representEquiv (X : Base) : (represent X ⟶ scalars.obj) ≃+* MaxPlus ℤ where
  toFun f := f.hom.app (op X) (𝟙 X)
  invFun a := sectionMap (P := scalars.obj) (X := X) a
  left_inv f := Sheaf.hom_ext (yonedaEquiv.symm_apply_apply f.hom)
  right_inv a := sectionMap_id (P := scalars.obj) (X := X) a
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The semiring map from a generalized element of the point. -/
def atElement (p : SitePoint) {U : Sets} (u : stalk p U) :
    (U ⟶ scalars.obj) →+* stalk p scalars.obj where
  toFun f := p.sheafFiber.map f u
  map_zero' := Topos.Scalars.eval_zero p.sheafFiber scalars u
  map_one' := Topos.Scalars.eval_one p.sheafFiber scalars u
  map_add' f g := Topos.Scalars.eval_add p.sheafFiber u f g
  map_mul' f g := Topos.Scalars.eval_mul p.sheafFiber u f g

def scalarGerm (p : SitePoint) {X : Base} (x : p.fiber.obj X) :
    MaxPlus ℤ →+* stalk p scalars.obj :=
  (atElement p (labels p X x)).comp (representEquiv X).symm.toRingHom

theorem scalarGerm_apply (p : SitePoint) {X : Base} (x : p.fiber.obj X) (a : MaxPlus ℤ) :
    scalarGerm p x a = germ p scalars.obj x a :=
  section_label (P := scalars.obj) p x a

theorem scalarGerm_cases₂ (p : SitePoint) (s t : stalk p scalars.obj) :
    ∃ (x : p.fiber.obj base) (a b : MaxPlus ℤ),
      scalarGerm p x a = s ∧ scalarGerm p x b = t := by
  obtain ⟨X, x, a, b, rfl, rfl⟩ := germ_cases₂ s t
  obtain rfl : X = base := Subsingleton.elim _ _
  exact ⟨x, a, b, scalarGerm_apply p x a, scalarGerm_apply p x b⟩

end ArithmeticTensor.ArithmeticSite
