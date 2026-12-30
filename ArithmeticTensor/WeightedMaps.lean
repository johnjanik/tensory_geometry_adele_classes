module

public import ArithmeticTensor.CharacterWeights
public import ArithmeticTensor.FiniteTensor

/-! # Intertwiners and tensor products of character-weighted finite sets -/

@[expose] public section

open Equiv Matrix CategoryTheory
open scoped ArithmeticTensor Kronecker
noncomputable section

namespace ArithmeticTensor.FiniteFree

theorem mono_kron {I J R : Type} [DecidableEq I] [DecidableEq J] [CommSemiring R]
    (p : Perm I) (q : Perm J) (a : I → R) (b : J → R) :
    mono p a ⊗ₖ mono q b = mono (p.prodCongr q) (fun i => a i.1 * b i.2) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases hi : i = p k <;> by_cases hj : j = q l <;> simp [mono_apply,hi,hj]

namespace Weighted

variable {G : Type} [AddCommGroup G] (C E : Weighted G)

abbrev tensor : Weighted G where
  I := C.I × E.I
  p := {
    toFun d := (C.p d).prodCongr (E.p d)
    map_one' := by rw [map_one, map_one]; rfl
    map_mul' d e := by rw [map_mul, map_mul]; rfl }
  w i := C.w i.1 + E.w i.2
  inv d i := congrArg₂ (· + ·) (C.inv d i.1) (E.inv d i.2)

abbrev line (w : W G) : Weighted G where
  I := Unit
  p := 1
  w _ := w
  inv _ _ := rfl

variable [LinearOrder G] [IsOrderedAddMonoid G]

def matrix (d : D) : Matrix C.I C.I (MaxPlus G) := C.rep.A d

theorem act (d : D) : C.matrix d = mono (C.p d) (fun i => valT (C.w i (.ofMul d))) := rfl

theorem tensor_act (d : D) :
    (C.tensor E).matrix d = C.matrix d ⊗ₖ E.matrix d := by
  rw [act, act, act, mono_kron]
  exact congrArg (mono _) (funext fun _ => valT_add _ _)

variable {C E}

/-- All intertwiners, including singular ones, can be checked entry by entry. -/
def Intertwines (C E : Weighted G) (B : Matrix E.I C.I (MaxPlus G)) : Prop :=
  ∀ d, B * C.matrix d = E.matrix d * B

theorem entry_iff (B : Matrix E.I C.I (MaxPlus G)) :
    Intertwines C E B ↔ ∀ d i j,
      B (E.p d i) (C.p d j) * valT (C.w j (.ofMul d)) =
        valT (E.w i (.ofMul d)) * B i j := by
  have e (d : D) (i : E.I) (j : C.I) :
      (B * C.matrix d) (E.p d i) j = (E.matrix d * B) (E.p d i) j ↔
        B (E.p d i) (C.p d j) * valT (C.w j (.ofMul d)) =
          valT (E.w i (.ofMul d)) * B i j := by
    rw [act, act, mul_mono, mono_mul, invariant, invariant]
    simp
  constructor
  · intro h d i j
    exact (e d i j).mp (congrFun₂ (h d) _ _)
  · intro h d
    ext k j
    obtain ⟨i,rfl⟩ := (E.p d).surjective k
    exact (e d i j).mpr (h d i j)

variable {B : Matrix E.I C.I (MaxPlus G)}

theorem same_weight [DivisibleWeights G] (h : Intertwines C E B)
    {i j} (hn : B i j ≠ 0) : C.w j = E.w i := by
  apply AddMonoidHom.ext
  intro g
  let n := Nat.card (Perm C.I × Perm E.I)
  have hn' : 0 < n := Nat.card_pos
  have e : (C.p.prod E.p) (g.toMul ^ n) = 1 := by rw [map_pow]; exact pow_card_eq_one'
  have hc : C.p (g.toMul ^ n) = 1 := congrArg Prod.fst e
  have he : E.p (g.toMul ^ n) = 1 := congrArg Prod.snd e
  have eq := (entry_iff B).mp h (g.toMul ^ n) i j
  rw [hc, he, Perm.one_apply, Perm.one_apply, ofMul_pow, map_nsmul, map_nsmul,
    mul_comm (valT _)] at eq
  obtain ⟨a,ha⟩ := (ArithmeticSite.maxCases _).resolve_left hn
  rw [ha] at eq
  exact smul_cancel hn' (valT_injective ((unitT a).isUnit.mul_left_cancel eq))

theorem equivariant [DivisibleWeights G] (h : Intertwines C E B)
    (d : D) (i : E.I) (j : C.I) : B (E.p d i) (C.p d j) = B i j := by
  have eq := (entry_iff B).mp h d i j
  apply (unitT (C.w j (.ofMul d))).isUnit.mul_right_cancel
  change _ * valT _ = _ * valT _
  rw [eq]
  by_cases e : B i j = 0
  · rw [e, mul_zero, zero_mul]
  · rw [same_weight h e, mul_comm]

theorem lin_intertwines (f : C.I → E.I)
    (hp : ∀ d i, f (C.p d i) = E.p d (f i)) (hw : ∀ i, E.w (f i) = C.w i) :
    Intertwines C E (lin f) := by
  rw [entry_iff]
  intro d i j
  simp only [lin_apply, hp, EmbeddingLike.apply_eq_iff_eq]
  split
  · next h => rw [h, hw, one_mul, mul_one]
  · rw [zero_mul, mul_zero]

end Weighted
end ArithmeticTensor.FiniteFree
