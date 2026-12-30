module

public import ArithmeticTensor.Adele
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# Idèle classes as symmetries of the adèle action groupoid

Page 3, final paragraph. Keep all adèles as objects. Passing to natural
isomorphism classes of endofunctors identifies exactly those idèles whose
ratio is principal. The quotient on the acting group is Mathlib's
`IdeleClassGroup`, as in `GaussianFoundations.Ideles.Class` in constantterm/gln.
-/

@[expose] public section

open CategoryTheory NumberField
open scoped NumberField.AdeleRing

noncomputable section

namespace ArithmeticTensor

variable (K : Type*) [Field K] [NumberField K]

/-- The groupoid with all adèles as objects and field multipliers as arrows. -/
abbrev AdeleGroupoid := ActionCategory Kˣ 𝔸[K]

variable {K}

/-- An idèle multiplies each object and leaves each arrow label unchanged. -/
def ideleFunctor (u : IdeleGroup (𝓞 K) K) : AdeleGroupoid K ⥤ AdeleGroupoid K where
  obj a := ActionCategory.objEquiv Kˣ 𝔸[K] (u.val * a.back)
  map {a b} f := Functor.Elements.homMk f.hom (by
    let k : Kˣ := f.hom
    have hf : k • a.back = b.back := f.map_val
    change k • (u.val * a.back) = u.val * b.back
    rw [← hf, Units.smul_def, Units.smul_def, Algebra.smul_def, Algebra.smul_def, mul_left_comm])
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A constant field multiplier is natural between label-preserving functors
whenever it carries the first image of each object to the second. -/
def multiplierIso {F H : AdeleGroupoid K ⥤ AdeleGroupoid K} (k : Kˣ)
    (obj : ∀ a, k • (F.obj a).back = (H.obj a).back)
    (arrows : ∀ {a b} (f : a ⟶ b), (F.map f).hom = (H.map f).hom) : F ≅ H :=
  NatIso.ofComponents (fun a => asIso (Functor.Elements.homMk k (obj a))) (by
    intro a b f
    apply Functor.Elements.hom_ext
    exact (congrArg (fun g : Kˣ => k * g) (arrows f)).trans (mul_comm k _))

/-- A principal idèle acts by a functor naturally isomorphic to the identity. -/
def principalIdeleIso (k : Kˣ) :
    𝟭 (AdeleGroupoid K) ≅ ideleFunctor (IdeleGroup.unitEmbedding (𝓞 K) K k) :=
  multiplierIso k (fun a => by
    change k • a.back = algebraMap K 𝔸[K] k.val * a.back
    rw [Units.smul_def, Algebra.smul_def]) (fun _ => rfl)

/-- Multiplication by the unit idèle acts as the identity. -/
def ideleFunctorOneIso (K : Type*) [Field K] [NumberField K] :
    ideleFunctor (1 : IdeleGroup (𝓞 K) K) ≅ 𝟭 (AdeleGroupoid K) :=
  multiplierIso 1 (fun a => by
    rw [one_smul]
    exact one_mul a.back) (fun _ => rfl)

/-- The two multiplications agree with multiplication by the product. -/
def ideleFunctorMulIso (u v : IdeleGroup (𝓞 K) K) :
    ideleFunctor (u * v) ≅ ideleFunctor u ⋙ ideleFunctor v :=
  multiplierIso 1 (fun a => by
    rw [one_smul]
    change (u.val * v.val) * a.back = v.val * (u.val * a.back)
    rw [mul_comm u.val, mul_assoc]) (fun _ => rfl)

/-- The inverse symmetry is given by the inverse idèle. -/
def ideleEquivalence (u : IdeleGroup (𝓞 K) K) : AdeleGroupoid K ≌ AdeleGroupoid K :=
  let cancel (v w : IdeleGroup (𝓞 K) K) (h : v * w = 1) :
      ideleFunctor v ⋙ ideleFunctor w ≅ 𝟭 (AdeleGroupoid K) :=
    (ideleFunctorMulIso v w).symm ≪≫ eqToIso (congrArg ideleFunctor h) ≪≫ ideleFunctorOneIso K
  CategoryTheory.Equivalence.mk (ideleFunctor u) (ideleFunctor u⁻¹)
    (cancel u u⁻¹ (mul_inv_cancel u)).symm (cancel u⁻¹ u (inv_mul_cancel u))

attribute [local instance] endofunctorMonoidalCategory

variable (K)

/-- Composition is multiplication in the monoid of endofunctors modulo
natural isomorphism. -/
def ideleAction : IdeleGroup (𝓞 K) K →* Skeleton (AdeleGroupoid K ⥤ AdeleGroupoid K) where
  toFun u := toSkeleton (ideleFunctor u)
  map_one' := congr_toSkeleton_of_iso (ideleFunctorOneIso K)
  map_mul' u v := (congr_toSkeleton_of_iso (ideleFunctorMulIso u v)).trans
    (Skeleton.toSkeleton_tensorObj (ideleFunctor u) (ideleFunctor v))

/-- Evaluating a natural isomorphism at the adèle 1 detects a principal idèle. -/
theorem ideleAction_ker :
    (ideleAction K).ker = IdeleGroup.principalSubgroup (𝓞 K) K := by
  ext u
  rw [MonoidHom.mem_ker]
  change toSkeleton (ideleFunctor u) = toSkeleton (𝟭 _) ↔ _
  rw [toSkeleton_eq_toSkeleton_iff]
  constructor
  · rintro ⟨e⟩
    let f := e.inv.app (ActionCategory.objEquiv Kˣ 𝔸[K] 1)
    let k : Kˣ := f.hom
    have hf : k • (1 : 𝔸[K]) = u.val * 1 := f.map_val
    refine ⟨k, Units.ext ?_⟩
    rw [Units.smul_def, Algebra.smul_def, mul_one, mul_one] at hf
    exact hf
  · rintro ⟨k, rfl⟩
    exact ⟨(principalIdeleIso k).symm⟩

/-- The idèle class group acts on the groupoid up to natural isomorphism. -/
def ideleClassAction :
    IdeleClassGroup (𝓞 K) K →* Skeleton (AdeleGroupoid K ⥤ AdeleGroupoid K) :=
  QuotientGroup.lift _ (ideleAction K) (ideleAction_ker K).ge

theorem ideleClassAction_injective : Function.Injective (ideleClassAction K) :=
  (QuotientGroup.injective_lift_iff _ _ _).mpr (ideleAction_ker K).symm

variable {K}

@[simp]
theorem ideleClassAction_mk (u : IdeleGroup (𝓞 K) K) :
    ideleClassAction K (u : IdeleClassGroup (𝓞 K) K) = toSkeleton (ideleFunctor u) := rfl

/-- Two idèles give naturally isomorphic functors exactly when their classes coincide. -/
theorem ideleFunctor_iso_iff (u v : IdeleGroup (𝓞 K) K) :
    Nonempty (ideleFunctor u ≅ ideleFunctor v) ↔
      (u : IdeleClassGroup (𝓞 K) K) = (v : IdeleClassGroup (𝓞 K) K) := by
  rw [← toSkeleton_eq_toSkeleton_iff, ← (ideleClassAction_injective K).eq_iff,
    ideleClassAction_mk, ideleClassAction_mk]

end ArithmeticTensor
