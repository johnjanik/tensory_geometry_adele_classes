module

public import ArithmeticTensor.MarkedTensor

/-!
# Local stabilizers of marked tensors (page 8)

A tensor word records a finite, parenthesized product of factors. The
same label can occur more than once, including in different words.
The acting group changes the basis of each labelled fiber just once.
We transport the ordinary tensor product action through the canonical
comparison isomorphisms, also after extension of scalars.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct
noncomputable section
universe u v

namespace ArithmeticTensor

namespace GL
variable {A : Type*} [CommSemiring A] {M N P : Type*}
    [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]
    [AddCommMonoid P] [Module A P] (e : P ≃ₗ[A] M ⊗[A] N)

/-- Tensor two linear automorphisms in the coordinates supplied by e. -/
def combine (f : GL A M) (g : GL A N) : GL A P :=
  (e.trans (TensorProduct.congr f g)).trans e.symm

theorem combine_apply (f : GL A M) (g : GL A N) (z : P) :
    e (combine e f g z) = TensorProduct.congr f g (e z) :=
  e.apply_symm_apply _

def combineHom {H : Type*} [Group H] (f : H →* GL A M) (g : H →* GL A N) :
    H →* GL A P :=
  MonoidHom.mk' (fun h => combine e (f h) (g h)) (by
    intro h k
    apply LinearEquiv.ext
    intro z
    apply e.injective
    rw [map_mul, map_mul, mul_apply_eq_comp, combine_apply, combine_apply, combine_apply,
      TensorProduct.congr_mul, mul_apply_eq_comp])

end GL

namespace ESheaf
variable {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X]
    {R : Type} [CommSemiring R] {B : Scalars R G X}
    (A : Type v) [CommSemiring A] [Algebra R A]

abbrev Extended (E : ESheaf B) (x : X) := A ⊗[R] E.fiber x

theorem evaluateOver_tmul (E : ESheaf B) (x : X) (η : TensorAut B x) (b : A) (m : E.fiber x) :
    evaluateOver A E x η (b ⊗ₜ[R] m) = b ⊗ₜ[R] (evaluate E x η m) :=
  LinearEquiv.baseChange_tmul R A _ _ b m

theorem evaluate_unit (x : X) (η : TensorAut B x) : evaluate (unit B) x η = 1 := by
  apply LinearEquiv.ext
  intro z
  obtain ⟨r,rfl⟩ := (unitEquiv B x).symm.surjective z
  change evaluate (unit B) x η (r • unitVec B x) = r • unitVec B x
  rw [map_smul]
  exact congrArg (r • ·) (tensorIsoOfAut η).property.unit

theorem evaluateOver_unit (x : X) (η : TensorAut B x) : evaluateOver A (unit B) x η = 1 := by
  change LinearEquiv.baseChange R A _ _ (evaluate (unit B) x η) = 1
  rw [evaluate_unit, LinearEquiv.baseChange_one]

section Binary
variable [ContinuousConstSMul G X] (E F : ESheaf B) (x : X)

/-- Split the fiber of the product into the two base-changed fibers. -/
def splitOver : Extended A (tensor E F) x ≃ₗ[A] Extended A E x ⊗[A] Extended A F x :=
  (LinearEquiv.baseChange R A _ _ (tensorComparison E F x).symm).trans
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A _ _)

theorem splitOver_pure (b : A) (m : E.fiber x) (n : F.fiber x) :
    splitOver A E F x (b ⊗ₜ[R] (tensorComparison E F x (m ⊗ₜ[R] n))) =
      (b ⊗ₜ[R] m) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] n) := by
  rw [splitOver, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.symm_apply_apply, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]

theorem evaluate_pure (η : TensorAut B x) (m : E.fiber x) (n : F.fiber x) :
    evaluate (tensor E F) x η (tensorComparison E F x (m ⊗ₜ[R] n)) =
      tensorComparison E F x ((evaluate E x η m) ⊗ₜ[R] (evaluate F x η n)) :=
  (tensorIsoOfAut η).property.pair (purePair E F) m n

/-- The strong monoidal square, extended from R to A. -/
theorem evaluateOver_tensor (η : TensorAut B x) :
    evaluateOver A (tensor E F) x η = GL.combine (splitOver A E F x)
      (evaluateOver A E x η) (evaluateOver A F x η) := by
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul b w =>
    obtain ⟨y,rfl⟩ := (tensorComparison E F x).surjective w
    induction y using TensorProduct.inductionOn with
    | add c d hc hd => rw [map_add, TensorProduct.tmul_add, map_add, map_add, hc, hd]
    | tmul m n =>
      apply (splitOver A E F x).injective
      rw [evaluateOver_tmul, evaluate_pure, splitOver_pure, GL.combine_apply, splitOver_pure,
        TensorProduct.congr_tmul, evaluateOver_tmul, evaluateOver_tmul]

end Binary

/-- A finite product with its bracketing and labels, including the tensor unit. -/
inductive Word (I : Type*) where
  | empty
  | factor (i : I)
  | prod (p q : Word I)

variable {I : Type*} (E : I → ESheaf B) (x : X)

/-- The product of the general linear groups of the extended fibers. -/
abbrev Changes := ∀ i, GL A (Extended A (E i) x)

def evaluateAll : TensorAut B x →* Changes A E x :=
  MonoidHom.mk' (fun η i => evaluateOver A (E i) x η) (by
    intro η θ
    exact funext fun i => map_mul (evaluateOver A (E i) x) η θ)

variable [ContinuousConstSMul G X]

namespace Word

def obj : Word I → ESheaf B
  | empty => unit B
  | factor i => E i
  | prod p q => tensor (obj p) (obj q)

/-- On a product take the tensor product of the changes on its two factors. -/
def action : (w : Word I) → Changes A E x →* GL A (Extended A (w.obj E) x)
  | empty => 1
  | factor i => MonoidHom.mk' (fun g => g i) (fun _ _ => rfl)
  | prod p q => GL.combineHom (splitOver A (p.obj E) (q.obj E) x)
      (action p) (action q)

theorem action_evaluate (w : Word I) (η : TensorAut B x) :
    w.action A E x (evaluateAll A E x η) = evaluateOver A (w.obj E) x η := by
  induction w with
  | empty => exact (evaluateOver_unit A x η).symm
  | factor i => rfl
  | prod p q hp hq =>
    change GL.combine (splitOver A (p.obj E) (q.obj E) x)
        (p.action A E x (evaluateAll A E x η)) (q.action A E x (evaluateAll A E x η)) =
      evaluateOver A (tensor (p.obj E) (q.obj E)) x η
    rw [hp, hq, evaluateOver_tensor]

/-- The subgroup G_{t,x}(A) of simultaneous basis changes preserving t. -/
def stabilizer (w : Word I) (t : unit B ⟶ w.obj E) : Subgroup (Changes A E x) :=
  (GL.fixing A (markedOver A t x)).comap (w.action A E x)

theorem mem_stabilizer (w : Word I) (t : unit B ⟶ w.obj E) (g : Changes A E x) :
    g ∈ w.stabilizer A E x t ↔ w.action A E x g (markedOver A t x) = markedOver A t x :=
  Iff.rfl

theorem mem_factor (i : I) (t : unit B ⟶ E i) (g : Changes A E x) :
    g ∈ (factor i).stabilizer A E x t ↔ g i ∈ GL.fixing A (markedOver A t x) :=
  Iff.rfl

/-- In tensor product coordinates this is the usual invariance equation. -/
theorem mem_prod (p q : Word I) (t : unit B ⟶ (prod p q).obj E) (g : Changes A E x) :
    g ∈ (prod p q).stabilizer A E x t ↔
      let z := splitOver A (p.obj E) (q.obj E) x (markedOver A t x)
      TensorProduct.congr (p.action A E x g) (q.action A E x g) z = z := by
  let e := splitOver A (p.obj E) (q.obj E) x
  let z : Extended A (tensor (p.obj E) (q.obj E)) x := markedOver A t x
  change GL.combine e (p.action A E x g) (q.action A E x g) z = z ↔
    TensorProduct.congr (p.action A E x g) (q.action A E x g) (e z) = e z
  rw [← e.injective.eq_iff, GL.combine_apply]

theorem evaluate_mem (w : Word I) (t : unit B ⟶ w.obj E) (η : TensorAut B x) :
    evaluateAll A E x η ∈ w.stabilizer A E x t := by
  rw [mem_stabilizer, action_evaluate, evaluateOver_marked]

/-- The comparison by evaluation on all labelled factors. -/
def comparison (w : Word I) (t : unit B ⟶ w.obj E) :
    TensorAut B x →* ↥(w.stabilizer A E x t) :=
  (evaluateAll A E x).codRestrict _ (w.evaluate_mem A E x t)

theorem comparison_apply (w : Word I) (t : unit B ⟶ w.obj E) (η : TensorAut B x) (i : I) :
    (w.comparison A E x t η).val i = LinearEquiv.baseChange R A _ _ (evaluate (E i) x η) :=
  rfl

end Word

variable {J : Type*} (w : J → Word I) (t : ∀ j, unit B ⟶ (w j).obj E)

/-- Several tensors may have different words in the same sheaves. -/
def jointStabilizer : Subgroup (Changes A E x) :=
  ⨅ j, (w j).stabilizer A E x (t j)

theorem mem_jointStabilizer (g : Changes A E x) :
    g ∈ jointStabilizer A E x w t ↔
      ∀ j, (w j).action A E x g (markedOver A (t j) x) = markedOver A (t j) x :=
  Subgroup.mem_iInf

def jointComparison : TensorAut B x →* ↥(jointStabilizer A E x w t) :=
  (evaluateAll A E x).codRestrict _ fun η =>
    Subgroup.mem_iInf.mpr fun j => (w j).evaluate_mem A E x (t j) η

theorem jointComparison_apply (η : TensorAut B x) (i : I) :
    (jointComparison A E x w t η).val i = LinearEquiv.baseChange R A _ _ (evaluate (E i) x η) :=
  rfl

end ESheaf
end ArithmeticTensor
