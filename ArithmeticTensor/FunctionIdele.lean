module

public import ArithmeticTensor.FunctionReconstruction
public import ArithmeticTensor.UnitAction

/-!
# Idèle classes of a global function field

Idèles multiply the whole adèle space, including its nonunits. This
symmetry on objects descends to a faithful action of idèle classes on
the action groupoid up to natural isomorphism (page 3).
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.FunctionAdeles

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

abbrev IdeleGroup := (AdeleRing F K)ˣ

abbrev principalIdele : Kˣ →* IdeleGroup F K := UnitAction.principal K (AdeleRing F K)

theorem principalIdele_injective : Function.Injective (principalIdele F K) :=
  fun _ _ h => Units.ext (AdeleRing.algebraMap_injective F K (congrArg Units.val h))

abbrev IdeleClassGroup := IdeleGroup F K ⧸ (principalIdele F K).range

variable {F K}

def ideleHomeomorph (u : IdeleGroup F K) : AdeleRing F K ≃ₜ AdeleRing F K :=
  Homeomorph.smul u

def ideleFunctor (u : IdeleGroup F K) : AdeleGroupoid F K ⥤ AdeleGroupoid F K :=
  UnitAction.translate K u

theorem ideleFunctor_obj (u : IdeleGroup F K) (a : AdeleGroupoid F K) :
    ((ideleFunctor u).obj a).back = ideleHomeomorph u a.back := rfl

def ideleEquivalence (u : IdeleGroup F K) : AdeleGroupoid F K ≌ AdeleGroupoid F K :=
  UnitAction.equivalence K u

variable (F K)

def principalIdeleIso (k : Kˣ) :
    𝟭 (AdeleGroupoid F K) ≅ ideleFunctor (principalIdele F K k) :=
  UnitAction.principalIso K (AdeleRing F K) k

attribute [local instance] endofunctorMonoidalCategory

def ideleAction : IdeleGroup F K →* Skeleton (AdeleGroupoid F K ⥤ AdeleGroupoid F K) :=
  UnitAction.action K (AdeleRing F K)

theorem ideleAction_ker : (ideleAction F K).ker = (principalIdele F K).range :=
  UnitAction.action_ker K (AdeleRing F K)

def ideleClassAction :
    IdeleClassGroup F K →* Skeleton (AdeleGroupoid F K ⥤ AdeleGroupoid F K) :=
  UnitAction.classAction K (AdeleRing F K)

theorem ideleClassAction_injective : Function.Injective (ideleClassAction F K) :=
  UnitAction.classAction_injective K (AdeleRing F K)

variable {F K}

@[simp] theorem ideleClassAction_mk (u : IdeleGroup F K) :
    ideleClassAction F K (u : IdeleClassGroup F K) = toSkeleton (ideleFunctor u) := rfl

theorem ideleFunctor_iso_iff (u v : IdeleGroup F K) :
    Nonempty (ideleFunctor u ≅ ideleFunctor v) ↔
      (u : IdeleClassGroup F K) = (v : IdeleClassGroup F K) :=
  UnitAction.iso_iff K u v

end ArithmeticTensor.FunctionAdeles
