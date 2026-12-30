module

public import ArithmeticTensor.TensorGerms

/-! # The equivariant sheaf tensor product and its universal property -/

@[expose] public section

open Filter Topology CategoryTheory
open TensorProduct
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf.Tensor

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}
variable {E F H : ESheaf B} {x y z : X}

def push (E F : ESheaf B) (g : G) (p : g • x = y) :
    T E F x →ₛₗ[B.tr g p] T E F y := TensorProduct.map (E.tr g p) (F.tr g p)

theorem push_one (v : T E F x) : push E F 1 (one_smul G x) v = v := by
  induction v using TensorProduct.inductionOn with
  | tmul m n => rw [push, map_tmul, E.tr_one, F.tr_one]
  | add _ _ ih it => rw [map_add, ih, it]

theorem push_mul (g k : G) (p : g • x = y) (q : k • y = z) (v : T E F x) :
    push E F k q (push E F g p v) = push E F (k * g) (by rw [mul_smul, p, q]) v := by
  induction v using TensorProduct.inductionOn with
  | tmul m n => simp only [push, map_tmul, E.tr_mul, F.tr_mul]
  | add _ _ ih it => rw [map_add, map_add, map_add, ih, it]

theorem Good.push_section [ContinuousConstSMul G X] (g : G) {s}
    (h : Good E F s (g⁻¹ • x)) :
    Good E F (fun y => push E F g (smul_inv_smul g y) (s (g⁻¹ • y))) x := by
  generalize hv : g⁻¹ • x = v at h
  induction h with
  | zero => simpa using (Good.zero (E := E) (F := F) x)
  | pure hs ht =>
    subst_vars
    exact .pure (E.tr_good g hs) (F.tr_good g ht)
  | add _ _ ih it => simpa only [map_add] using (ih hv).add (it hv)
  | congr _ he ih =>
    apply (ih hv).congr
    rw [← hv] at he
    filter_upwards [(continuous_const_smul g⁻¹).continuousAt.eventually he] with y hy
    rw [hy]

theorem lift_good (β : Pairing E F H) {s} (hs : Good E F s x) :
    H.charts.good (fun y => lift (β.app y) (s y)) x := by
  induction hs with
  | zero => simpa using H.zero _
  | pure ha hb => exact β.good ha hb
  | add _ _ ih it => simpa only [map_add] using H.add ih it
  | congr _ he ih => exact H.charts.congr ih (he.mono fun y h => congrArg (lift (β.app y)) h)

theorem lift_equiv (β : Pairing E F H) (g : G) (p : g • x = y) (v : T E F x) :
    lift (β.app y) (push E F g p v) = H.tr g p (lift (β.app x) v) := by
  induction v using TensorProduct.inductionOn with
  | tmul m n => exact β.equiv g p m n
  | add _ _ ih it => simp only [map_add, ih, it]

end ArithmeticTensor.ESheaf.Tensor

namespace ArithmeticTensor.ESheaf

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  [ContinuousConstSMul G X] {R : Type} [CommSemiring R] {B : Scalars R G X}
  {E F H : ESheaf B}

/-- The sheaf tensor product over the structure sheaf, with diagonal transport. -/
abbrev tensor (E F : ESheaf B) : ESheaf B where
  M := Tensor.T E F
  charts := ⟨Tensor.Good E F, Tensor.Good.congr, Tensor.Good.nearby,
    Tensor.extend, Tensor.Good.agree⟩
  zero := Tensor.Good.zero
  add := Tensor.Good.add
  scale := Tensor.Good.scale
  tr g _ _ p := Tensor.push E F g p
  tr_one _ := Tensor.push_one
  tr_mul g k _ _ _ p q v := Tensor.push_mul g k p q v
  tr_good g _ _ h := Tensor.Good.push_section g h

/-- The universal pairing is the pure tensor on every stalk. -/
def purePair (E F : ESheaf B) : Pairing E F (tensor E F) where
  app x := TensorProduct.mk (B.O x) (E.M x) (F.M x)
  good := Tensor.Good.pure
  equiv _ _ _ _ _ _ := rfl

def Pairing.lift (β : Pairing E F H) : tensor E F ⟶ H :=
  (⟨fun x => TensorProduct.lift (β.app x), fun {_ _} h => Tensor.lift_good β h,
    fun g _ _ p v => Tensor.lift_equiv β g p v⟩ : Hom (tensor E F) H)

theorem Pairing.lift_pure (β : Pairing E F H) (x : X) (m : E.M x) (n : F.M x) :
    β.lift.app x (m ⊗ₜ[B.O x] n) = β.app x m n := rfl

/-- A morphism out of the sheaf tensor product is uniquely specified by a
local equivariant bilinear pairing. -/
theorem Pairing.lift_unique (β : Pairing E F H) (f : tensor E F ⟶ H)
    (h : ∀ x (m : E.M x) (n : F.M x), f.app x (m ⊗ₜ[B.O x] n) = β.app x m n) :
    f = β.lift := by
  apply Hom.ext
  funext x
  apply TensorProduct.ext
  apply LinearMap.ext
  intro m
  apply LinearMap.ext
  intro n
  exact h x m n

end ArithmeticTensor.ESheaf
