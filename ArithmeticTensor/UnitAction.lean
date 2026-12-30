module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.CategoryTheory.Action
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Unit symmetries of the scalar action groupoid

The last paragraph of page 3 uses only a commutative algebra. This gives
the same proof for both kinds of global field, including the converse
obtained by evaluating a natural isomorphism at the object 1.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.UnitAction

variable (K A : Type*) [CommRing K] [CommRing A] [Algebra K A]

abbrev principal : Kˣ →* Aˣ := Units.map (algebraMap K A).toMonoidHom

abbrev Classes := Aˣ ⧸ (principal K A).range

abbrev Groupoid := ActionCategory Kˣ A

variable {A}

/-- Left multiplication on objects, fixing the labels of all arrows. -/
def translate (u : Aˣ) : Groupoid K A ⥤ Groupoid K A where
  obj a := ActionCategory.objEquiv Kˣ A (u.val * a.back)
  map {a b} f := Functor.Elements.homMk f.hom (by
    let k : Kˣ := f.hom
    have hf : k • a.back = b.back := f.map_val
    change k • (u.val * a.back) = u.val * b.back
    rw [← hf, Units.smul_def, Units.smul_def, Algebra.smul_def, Algebra.smul_def, mul_left_comm])
  map_id _ := rfl
  map_comp _ _ := rfl

variable {K} in
/-- A constant multiplier gives a natural isomorphism between functors
agreeing on labels, provided it carries each object image to the other. -/
def multiplierIso {F H : Groupoid K A ⥤ Groupoid K A} (k : Kˣ)
    (obj : ∀ a, k • (F.obj a).back = (H.obj a).back)
    (arrows : ∀ {a b} (f : a ⟶ b), (F.map f).hom = (H.map f).hom) : F ≅ H :=
  NatIso.ofComponents (fun a => asIso (Functor.Elements.homMk k (obj a))) (by
    intro a b f
    apply Functor.Elements.hom_ext
    exact (congrArg (fun g : Kˣ => k * g) (arrows f)).trans (mul_comm k _))

variable (A)

/-- A unit from the scalar ring acts by a functor isomorphic to the identity. -/
def principalIso (k : Kˣ) : 𝟭 (Groupoid K A) ≅ translate K (principal K A k) :=
  multiplierIso k (fun a => by
    change k • a.back = algebraMap K A k.val * a.back
    rw [Units.smul_def, Algebra.smul_def]) (fun _ => rfl)

def oneIso : translate K (1 : Aˣ) ≅ 𝟭 (Groupoid K A) :=
  multiplierIso 1 (fun a => by
    rw [one_smul]
    exact one_mul a.back) (fun _ => rfl)

variable {A}

def mulIso (u v : Aˣ) : translate K (u * v) ≅ translate K u ⋙ translate K v :=
  multiplierIso 1 (fun a => by
    rw [one_smul]
    change (u.val * v.val) * a.back = v.val * (u.val * a.back)
    rw [mul_comm u.val, mul_assoc]) (fun _ => rfl)

/-- The inverse symmetry is multiplication by the inverse unit. -/
def equivalence (u : Aˣ) : Groupoid K A ≌ Groupoid K A :=
  let cancel (v w : Aˣ) (h : v * w = 1) :
      translate K v ⋙ translate K w ≅ 𝟭 (Groupoid K A) :=
    (mulIso K v w).symm ≪≫ eqToIso (congrArg (translate K) h) ≪≫ oneIso K A
  CategoryTheory.Equivalence.mk (translate K u) (translate K u⁻¹)
    (cancel u u⁻¹ (mul_inv_cancel u)).symm (cancel u⁻¹ u (inv_mul_cancel u))

attribute [local instance] endofunctorMonoidalCategory

variable (A)

def action : Aˣ →* Skeleton (Groupoid K A ⥤ Groupoid K A) where
  toFun u := toSkeleton (translate K u)
  map_one' := congr_toSkeleton_of_iso (oneIso K A)
  map_mul' u v := (congr_toSkeleton_of_iso (mulIso K u v)).trans
    (Skeleton.toSkeleton_tensorObj (translate K u) (translate K v))

theorem action_ker : (action K A).ker = (principal K A).range := by
  ext u
  rw [MonoidHom.mem_ker]
  change toSkeleton (translate K u) = toSkeleton (𝟭 _) ↔ _
  rw [toSkeleton_eq_toSkeleton_iff]
  constructor
  · rintro ⟨e⟩
    let f := e.inv.app (ActionCategory.objEquiv Kˣ A 1)
    let k : Kˣ := f.hom
    have hf : k • (1 : A) = u.val * 1 := f.map_val
    refine ⟨k, Units.ext ?_⟩
    rw [Units.smul_def, Algebra.smul_def, mul_one, mul_one] at hf
    exact hf
  · rintro ⟨k, rfl⟩
    exact ⟨(principalIso K A k).symm⟩

def classAction : Classes K A →* Skeleton (Groupoid K A ⥤ Groupoid K A) :=
  QuotientGroup.lift _ (action K A) (action_ker K A).ge

theorem classAction_injective : Function.Injective (classAction K A) :=
  (QuotientGroup.injective_lift_iff _ _ _).mpr (action_ker K A).symm

variable {A}

@[simp] theorem classAction_mk (u : Aˣ) :
    classAction K A (u : Classes K A) = toSkeleton (translate K u) := rfl

theorem iso_iff (u v : Aˣ) :
    Nonempty (translate K u ≅ translate K v) ↔ (u : Classes K A) = (v : Classes K A) := by
  rw [← toSkeleton_eq_toSkeleton_iff, ← (classAction_injective K A).eq_iff,
    classAction_mk, classAction_mk]

end ArithmeticTensor.UnitAction
