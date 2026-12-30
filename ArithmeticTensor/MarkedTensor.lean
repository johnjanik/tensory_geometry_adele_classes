module

public import ArithmeticTensor.LinearStabilizer
public import ArithmeticTensor.MonoidalFiber
public import ArithmeticTensor.FiniteFiber

/-!
# From fiber symmetries to the stabilizer of a tensor (page 8)

The source group uses tensor natural isomorphisms of the full fiber
functor. Evaluation at a sheaf is multiplicative. Naturality at a
marked arrow from the tensor unit forces its value to be fixed.
-/

@[expose] public section

open CategoryTheory
open scoped ArithmeticTensor TensorProduct
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X]
    {R : Type} [CommSemiring R] {B : Scalars R G X} {E F : ESheaf B}

/-- The group from the reconstruction theorem, with its composition law. -/
abbrev TensorAut (B : Scalars R G X) (x : X) := Aut (⟨x⟩ : FiberPoint B)

def tensorIsoOfAut {x : X} (a : TensorAut B x) : TensorIso B x x := a.asIso.hom

theorem tensorIsoOfAut_injective (B : Scalars R G X) (x : X) :
    Function.Injective (tensorIsoOfAut (B := B) (x := x)) :=
  fun _ _ h => Aut.ext (Iso.ext h)

def evaluate (E : ESheaf B) (x : X) : TensorAut B x →* GL R (E.fiber x) where
  toFun a := atFiber (tensorIsoOfAut a).val E
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

/-- The marked vector in the evaluated fiber. -/
def marked (t : unit B ⟶ E) (x : X) : E.fiber x := fiberMap t x (unitVec B x)

theorem evaluate_marked (t : unit B ⟶ E) (x : X) (a : TensorAut B x) :
    evaluate E x a (marked t x) = marked t x := by
  let η := tensorIsoOfAut a
  exact (natural η.val.hom t (unitVec B x)).trans (congrArg (fiberMap t x) η.property.unit)

/-- Evaluation with codomain restricted to the subgroup that fixes t. -/
def comparison (t : unit B ⟶ E) (x : X) :
    TensorAut B x →* ↥(GL.fixing R (marked t x)) :=
  (evaluate E x).codRestrict _ fun a => evaluate_marked t x a

/-- Extend both the evaluated vector and the linear automorphism. -/
def markedOver (A : Type*) [CommSemiring A] [Algebra R A] (t : unit B ⟶ E) (x : X) :
    A ⊗[R] E.fiber x := (1 : A) ⊗ₜ[R] marked t x

def evaluateOver (A : Type*) [CommSemiring A] [Algebra R A] (E : ESheaf B) (x : X) :
    TensorAut B x →* GL A (A ⊗[R] E.fiber x) where
  toFun a := LinearEquiv.baseChange R A _ _ (evaluate E x a)
  map_one' := by rw [map_one, LinearEquiv.baseChange_one]
  map_mul' a b := by rw [map_mul, LinearEquiv.baseChange_mul]

theorem evaluateOver_marked (A : Type*) [CommSemiring A] [Algebra R A]
    (t : unit B ⟶ E) (x : X) (a : TensorAut B x) :
    evaluateOver A E x a (markedOver A t x) = markedOver A t x := by
  change LinearEquiv.baseChange R A _ _ (evaluate E x a) (1 ⊗ₜ[R] marked t x) = _
  rw [LinearEquiv.baseChange_tmul, evaluate_marked]
  rfl

def comparisonOver (A : Type*) [CommSemiring A] [Algebra R A] (t : unit B ⟶ E) (x : X) :
    TensorAut B x →* ↥(GL.fixing A (markedOver A t x)) :=
  (evaluateOver A E x).codRestrict _ fun a => evaluateOver_marked A t x a

section
variable {G₀ X₀ : Type} [Group G₀] [TopologicalSpace X₀] [MulAction G₀ X₀]
    [ContinuousConstSMul G₀ X₀] (B₀ : Scalars R G₀ X₀) (x : X₀)

/-- Identification with Mathlib's monoidal natural automorphisms. -/
def monoidalAutEquiv :
    TensorAut B₀ x ≃* ↥(FiniteFree.monoidalAut (omega B₀ x)) where
  toFun a := ⟨.of (tensorIsoOfAut a).val,
    (isTensor_iff_isMonoidal _).mp (tensorIsoOfAut a).property⟩
  invFun a := Aut.of ((Groupoid.isoEquivHom (⟨x⟩ : FiberPoint B₀) ⟨x⟩).symm
    (show TensorIso B₀ x x from ⟨a.val.asIso, (isTensor_iff_isMonoidal _).mpr a.property⟩))
  left_inv _ := Aut.ext (Iso.ext rfl)
  right_inv _ := Subtype.ext (Aut.ext rfl)
  map_mul' _ _ := Subtype.ext (Aut.ext rfl)

end

end ArithmeticTensor.ESheaf
