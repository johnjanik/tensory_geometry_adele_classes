module

public import ArithmeticTensor.LocalFrame

/-! # Tensor products of finite locally free sheaves -/

@[expose] public section

open Filter Topology CategoryTheory
open scoped TensorProduct
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}
  {E F : ESheaf B} {x y : X}

variable [ContinuousConstSMul G X]

namespace LocalFrame

variable {ι κ : Type} (L : LocalFrame E ι) (N : LocalFrame F κ)

def product : LocalFrame (tensor E F) (ι × κ) where
  vec a y := L.vec a.1 y ⊗ₜ[B.O y] N.vec a.2 y
  coord a y := TensorProduct.lift
    (((LinearMap.mul (B.O y) (B.O y)).comp (L.coord a.1 y)).compl₂ (N.coord a.2 y))

theorem product_coord (i : ι) (j : κ) (m : E.M x) (n : F.M x) :
    (L.product N).coord (i, j) x (m ⊗ₜ[B.O x] n) = L.coord i x m * N.coord j x n := rfl

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem product_read (hl : L.Valid x) (hn : N.Valid x) (i : ι) (j : κ)
    {s : ∀ y, Tensor.T E F y} (hs : Tensor.Good E F s x) :
    B.charts.good (fun y => (L.product N).coord (i, j) y (s y)) x := by
  induction hs with
  | zero => simpa using B.zero _
  | pure ha hb => exact B.mul (hl.read i ha) (hn.read j hb)
  | add _ _ ih it => simpa only [map_add] using B.add (ih hl hn) (it hl hn)
  | congr _ he ih =>
    exact B.charts.congr (ih hl hn) (he.mono fun y hy =>
      congrArg ((L.product N).coord (i, j) y) hy)

theorem product_valid (hl : L.Valid x) (hn : N.Valid x) : (L.product N).Valid x where
  good a := Tensor.Good.pure (hl.good a.1) (hn.good a.2)
  read a {s} hs := L.product_read N hl hn a.1 a.2 hs
  delta := by
    rintro ⟨i, j⟩ ⟨k, l⟩
    change L.coord i x (L.vec k x) * N.coord j x (N.vec l x) = _
    rw [hl.delta, hn.delta]
    by_cases h : i = k <;> by_cases e : j = l <;> simp [h, e]
  expand := by
    intro t
    change Tensor.T E F x at t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, add_smul, Finset.sum_add_distrib, ha, hb]
    | tmul m n =>
      rw [Fintype.sum_prod_type]
      change (∑ i, ∑ j, (L.coord i x m * N.coord j x n) •
        (L.vec i x ⊗ₜ[B.O x] N.vec j x)) = m ⊗ₜ[B.O x] n
      conv_rhs => rw [← hl.expand m, ← hn.expand n, TensorProduct.sum_tmul]
      simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', smul_smul, mul_comm]

end LocalFrame

theorem finiteLocallyFree_tensor (hE : finiteLocallyFree B E) (hF : finiteLocallyFree B F) :
    finiteLocallyFree B (tensor E F) := by
  apply LocalFrame.of_frames
  intro x
  obtain ⟨m, L, hl⟩ := LocalFrame.exists_at hE x
  obtain ⟨n, N, hn⟩ := LocalFrame.exists_at hF x
  exact ⟨Fin m × Fin n, inferInstance, inferInstance, L.product N,
    (hl.and hn).mono fun _ h => L.product_valid N h.1 h.2⟩

end ArithmeticTensor.ESheaf
