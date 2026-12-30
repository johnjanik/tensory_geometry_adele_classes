module

public import ArithmeticTensor.Adele
public import ArithmeticTensor.UnitAction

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
def ideleFunctor (u : IdeleGroup (𝓞 K) K) : AdeleGroupoid K ⥤ AdeleGroupoid K :=
  UnitAction.translate K u

/-- A constant field multiplier is natural between label-preserving functors
whenever it carries the first image of each object to the second. -/
def multiplierIso {F H : AdeleGroupoid K ⥤ AdeleGroupoid K} (k : Kˣ)
    (obj : ∀ a, k • (F.obj a).back = (H.obj a).back)
    (arrows : ∀ {a b} (f : a ⟶ b), (F.map f).hom = (H.map f).hom) : F ≅ H :=
  UnitAction.multiplierIso k obj arrows

/-- A principal idèle acts by a functor naturally isomorphic to the identity. -/
def principalIdeleIso (k : Kˣ) :
    𝟭 (AdeleGroupoid K) ≅ ideleFunctor (IdeleGroup.unitEmbedding (𝓞 K) K k) :=
  UnitAction.principalIso K 𝔸[K] k

/-- Multiplication by the unit idèle acts as the identity. -/
def ideleFunctorOneIso (K : Type*) [Field K] [NumberField K] :
    ideleFunctor (1 : IdeleGroup (𝓞 K) K) ≅ 𝟭 (AdeleGroupoid K) :=
  UnitAction.oneIso K 𝔸[K]

/-- The two multiplications agree with multiplication by the product. -/
def ideleFunctorMulIso (u v : IdeleGroup (𝓞 K) K) :
    ideleFunctor (u * v) ≅ ideleFunctor u ⋙ ideleFunctor v :=
  UnitAction.mulIso K u v

/-- The inverse symmetry is given by the inverse idèle. -/
def ideleEquivalence (u : IdeleGroup (𝓞 K) K) : AdeleGroupoid K ≌ AdeleGroupoid K :=
  UnitAction.equivalence K u

attribute [local instance] endofunctorMonoidalCategory

variable (K)

/-- Composition is multiplication in the monoid of endofunctors modulo
natural isomorphism. -/
def ideleAction : IdeleGroup (𝓞 K) K →* Skeleton (AdeleGroupoid K ⥤ AdeleGroupoid K) :=
  UnitAction.action K 𝔸[K]

/-- Evaluating a natural isomorphism at the adèle 1 detects a principal idèle. -/
theorem ideleAction_ker :
    (ideleAction K).ker = IdeleGroup.principalSubgroup (𝓞 K) K :=
  UnitAction.action_ker K 𝔸[K]

/-- The idèle class group acts on the groupoid up to natural isomorphism. -/
def ideleClassAction :
    IdeleClassGroup (𝓞 K) K →* Skeleton (AdeleGroupoid K ⥤ AdeleGroupoid K) :=
  UnitAction.classAction K 𝔸[K]

theorem ideleClassAction_injective : Function.Injective (ideleClassAction K) :=
  UnitAction.classAction_injective K 𝔸[K]

variable {K}

@[simp]
theorem ideleClassAction_mk (u : IdeleGroup (𝓞 K) K) :
    ideleClassAction K (u : IdeleClassGroup (𝓞 K) K) = toSkeleton (ideleFunctor u) := rfl

/-- Two idèles give naturally isomorphic functors exactly when their classes coincide. -/
theorem ideleFunctor_iso_iff (u v : IdeleGroup (𝓞 K) K) :
    Nonempty (ideleFunctor u ≅ ideleFunctor v) ↔
      (u : IdeleClassGroup (𝓞 K) K) = (v : IdeleClassGroup (𝓞 K) K) :=
  UnitAction.iso_iff K u v

end ArithmeticTensor
