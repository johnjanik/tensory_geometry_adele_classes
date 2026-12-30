module

public import ArithmeticTensor.Fiber

/-!
# Tensor natural isomorphisms in terms of bilinear maps

We use the universal property formulation of tensor compatibility. The
components preserve the unit and commute with every equivariant bilinear
pairing of sheaves. This includes tensoring two sections and allows
arbitrary targets, without a choice of a sheafification functor.
-/

@[expose] public section

open Filter Topology CategoryTheory
open scoped TensorProduct
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}
variable {E F H : ESheaf B} {x y z : X}

/-- All local bilinear operations with equivariance. -/
structure Pairing (E F H : ESheaf B) where
  app (x : X) : E.M x →ₗ[B.O x] F.M x →ₗ[B.O x] H.M x
  good {s t} {x : X} : E.charts.good s x → F.charts.good t x →
    H.charts.good (fun y => app y (s y) (t y)) x
  equiv (g : G) {x y : X} (p : g • x = y) (m : E.M x) (n : F.M x) :
    app y (E.tr g p m) (F.tr g p n) = H.tr g p (app x m n)

/-- Extend a bilinear operation in both variables by the scalar extension property. -/
def Pairing.eval (β : Pairing E F H) (x : X) :
    E.fiber x →ₗ[R] F.fiber x →ₗ[R] H.fiber x :=
  desc (E := E) (x := x) {
    toFun := fun m => desc (E := F) (x := x) ((H.germ x).comp (β.app x m))
    map_add' := fun m n => by
      apply fiber_ext
      intro a
      simp only [LinearMap.add_apply, desc_germ, LinearMap.comp_apply, map_add]
    map_smul' := fun r m => by
      apply fiber_ext
      intro a
      simp only [LinearMap.smul_apply, desc_germ, LinearMap.comp_apply, map_smul, map_smulₛₗ] }

theorem Pairing.eval_germ (β : Pairing E F H) (m : E.M x) (n : F.M x) :
    β.eval x (E.germ x m) (F.germ x n) = H.germ x (β.app x m n) := by
  unfold eval
  rw [desc_germ]
  exact desc_germ _ _

theorem Pairing.eval_transport (β : Pairing E F H) (g : G) (p : g • x = y)
    (v : E.fiber x) (w : F.fiber x) :
    H.transport g p (β.eval x v w) = β.eval y (E.transport g p v) (F.transport g p w) := by
  have h : (β.eval x).compr₂ (H.transport g p) =
      ((β.eval y).comp (E.transport g p)).compl₂ (F.transport g p) := by
    apply fiber_ext
    intro m
    apply fiber_ext
    intro n
    change H.transport g p (β.eval x (E.germ x m) (F.germ x n)) =
      β.eval y (E.transport g p (E.germ x m)) (F.transport g p (F.germ x n))
    rw [eval_germ, transport_germ, transport_germ, transport_germ, eval_germ, β.equiv]
  exact LinearMap.congr_fun (LinearMap.congr_fun h v) w

/-- Distinguished element of the evaluated structure sheaf. -/
def unitVec (B : Scalars R G X) (x : X) : (unit B).fiber x := (unit B).germ x 1

/-- The evaluated unit is canonically the coefficient semiring. -/
def unitEquiv (B : Scalars R G X) (x : X) : (unit B).fiber x ≃ₗ[R] R := by
  let ev : B.O x →ₛₗ[B.ev x] R :=
    { B.ev x with map_smul' := fun r a => map_mul (B.ev x) r a }
  let f := desc (E := unit B) (x := x) ev
  let h := LinearMap.toSpanSingleton R ((unit B).fiber x) (unitVec B x)
  have hf (a : B.O x) : f ((unit B).germ x a) = B.ev x a := desc_germ (E := unit B) (x := x) ev a
  apply LinearEquiv.ofLinearMap f h
  · apply LinearMap.ext
    intro r
    change f (r • (unit B).germ x 1) = r
    rw [map_smul, hf, map_one, smul_eq_mul, mul_one]
  · apply fiber_ext
    intro m
    change f ((unit B).germ x m) • (unit B).germ x 1 = (unit B).germ x m
    rw [hf, ← map_smulₛₗ]
    exact congrArg ((unit B).germ x) (mul_one m)

@[simp] theorem unitEquiv_unitVec (B : Scalars R G X) (x : X) :
    unitEquiv B x (unitVec B x) = 1 := by
  let ev : B.O x →ₛₗ[B.ev x] R :=
    { B.ev x with map_smul' := fun r a => map_mul (B.ev x) r a }
  exact (desc_germ (E := unit B) (x := x) ev 1).trans (map_one (B.ev x))

def Unital (η : omega B x ≅ omega B y) : Prop :=
  component η.hom (unit B) (unitVec B x) = unitVec B y

/-- Tensor compatibility on the entire category, expressed by its bilinear maps. -/
structure IsTensor (η : omega B x ≅ omega B y) : Prop where
  unit : Unital η
  pair : ∀ {E F H : ESheaf B} (β : Pairing E F H) (v : E.fiber x) (w : F.fiber x),
    component η.hom H (β.eval x v w) =
      β.eval y (component η.hom E v) (component η.hom F w)

abbrev TensorIso (B : Scalars R G X) (x y : X) :=
  {η : omega B x ≅ omega B y // IsTensor η}

theorem shift_isTensor (B : Scalars R G X) (g : G) (p : g • x = y) :
    IsTensor (shiftIso B g p) := by
  constructor
  · change (unit B).transport g p ((unit B).germ x 1) = (unit B).germ y 1
    rw [transport_germ]
    exact congrArg ((unit B).germ y) (map_one (B.tr g p))
  · intro E F H β v w
    exact β.eval_transport g p v w

end ArithmeticTensor.ESheaf
