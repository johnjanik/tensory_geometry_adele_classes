module

public import ArithmeticTensor.RationalActions
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Symmetric monoidal structure of the based categories -/

@[expose] public section

open Matrix CategoryTheory Equiv
open scoped Kronecker MonoidalCategory
noncomputable section

namespace ArithmeticTensor.FiniteFree

section
variable {I J K L R S : Type} [CommSemiring R] [CommSemiring S]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

/-- The linearization of a map of bases. -/
def lin (f : I → J) : Matrix J I R := Matrix.of fun j i => if j = f i then 1 else 0

omit [DecidableEq I] in
theorem lin_apply (f : I → J) (j : J) (i : I) :
    (lin f : Matrix J I R) j i = if j = f i then 1 else 0 := rfl

omit [DecidableEq I] in
theorem map_lin (f : I → J) (r : R →+* S) : (lin f).map r = lin f := by
  ext
  simp [lin_apply, apply_ite r]

theorem lin_id : (lin (id : I → I) : Matrix I I R) = 1 := rfl

omit [DecidableEq I] [DecidableEq K] in
theorem mul_lin [Fintype J] (f : I → J) (A : Matrix K J R) (k : K) (i : I) :
    (A * lin (R := R) f) k i = A k (f i) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (f i) (Finset.mem_univ _)]
  · simp [lin_apply]
  · intro j _ h; simp [lin_apply,h]

omit [DecidableEq I] [DecidableEq K] in
theorem lin_mul [Fintype I] (e : I ≃ J) (A : Matrix I K R) (j : J) (k : K) :
    (lin (R := R) e * A) j k = A (e.symm j) k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (e.symm j) (Finset.mem_univ _)]
  · simp [lin_apply]
  · intro i _ h
    have hn : j ≠ e i := fun hh => h (by rw [hh]; simp)
    simp [lin_apply,hn]

omit [DecidableEq I] in
theorem lin_comp [Fintype J] (f : J → K) (g : I → J) :
    (lin (R := R) f * lin (R := R) g : Matrix K I R) = lin (f ∘ g) := Matrix.ext fun _ _ => mul_lin _ _ _ _

omit [DecidableEq I] [DecidableEq K] in
theorem lin_kron (f : I → J) (g : K → L) :
    (lin f : Matrix J I R) ⊗ₖ lin g = lin (Prod.map f g) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : i = f k <;> by_cases e : j = g l <;> simp [lin_apply,h,e]

omit [DecidableEq I] in
theorem lin_kron_one (f : I → J) : (lin f : Matrix J I R) ⊗ₖ (1 : Matrix K K R) =
    lin (Prod.map f id) := lin_kron f id

omit [DecidableEq I] in
theorem one_kron_lin (f : I → J) : (1 : Matrix K K R) ⊗ₖ lin f =
    lin (Prod.map id f) := lin_kron id f

omit [DecidableEq I] [DecidableEq K] in
theorem lin_naturality [Fintype J] [Fintype K] (e : I ≃ J) (d : K ≃ L)
    (A : Matrix K I R) (B : Matrix L J R)
    (h : ∀ i j, A i j = B (d i) (e j)) : lin (R := R) d * A = B * lin (R := R) e := by
  ext l i
  rw [lin_mul, mul_lin, h, apply_symm_apply]

end

namespace System
variable {M R : Type} [Monoid M] [CommSemiring R] {σ : M → R →+* R}

def reindex {X Y : System M R σ} (e : X.I ≃ Y.I)
    (h : ∀ n i j, X.A n i j = Y.A n (e i) (e j)) : X ≅ Y :=
  isoOfInv ⟨lin e, fun n => by rw [map_lin]; exact lin_naturality e e _ _ (h n)⟩
    (lin e.symm) (by dsimp only; rw [lin_comp, e.symm_comp_self]; rfl)
    (by dsimp only; rw [lin_comp, e.self_comp_symm]; rfl)

set_option backward.isDefEq.respectTransparency false

def assoc (X Y Z : System M R σ) :
    tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) :=
  reindex (prodAssoc X.I Y.I Z.I) fun _ _ _ => mul_assoc _ _ _

def left (X : System M R σ) : tensor (trivial σ) X ≅ X :=
  reindex (punitProd X.I) fun n i j => by
    exact one_mul _

def right (X : System M R σ) : tensor X (trivial σ) ≅ X :=
  reindex (prodPUnit X.I) fun n i j => by
    exact mul_one _

def swap (X Y : System M R σ) : tensor X Y ≅ tensor Y X :=
  reindex (prodComm X.I Y.I) fun _ _ _ => mul_comm _ _

instance : MonoidalCategoryStruct (System M R σ) where
  tensorObj := tensor
  tensorHom := tensorHom
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f X := tensorHom f (𝟙 X)
  tensorUnit := trivial σ
  associator := assoc
  leftUnitor := left
  rightUnitor := right

theorem tensor_mat {X Y Z W : System M R σ} (f : X ⟶ Y) (g : Z ⟶ W) :
    (f ⊗ₘ g).mat = f.mat ⊗ₖ g.mat := rfl

theorem wl_mat {Y Z : System M R σ} (X : System M R σ) (f : Y ⟶ Z) :
    (X ◁ f).mat = (1 : Matrix X.I X.I R) ⊗ₖ f.mat := rfl

theorem wr_mat {Y Z : System M R σ} (f : Y ⟶ Z) (X : System M R σ) :
    (f ▷ X).mat = f.mat ⊗ₖ (1 : Matrix X.I X.I R) := rfl

theorem assoc_mat (X Y Z : System M R σ) :
    (α_ X Y Z).hom.mat = lin (prodAssoc X.I Y.I Z.I) := rfl

theorem assoc_inv_mat (X Y Z : System M R σ) :
    (α_ X Y Z).inv.mat = lin (prodAssoc X.I Y.I Z.I).symm := rfl

theorem left_mat (X : System M R σ) : (λ_ X).hom.mat = lin (punitProd X.I) := rfl
theorem right_mat (X : System M R σ) : (ρ_ X).hom.mat = lin (prodPUnit X.I) := rfl
theorem swap_mat (X Y : System M R σ) : (swap X Y).hom.mat = lin (prodComm X.I Y.I) := rfl

instance : MonoidalCategory (System M R σ) := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun X Y => Hom.ext (one_kronecker_one (m := X.I) (n := Y.I) (α := R)))
  (tensorHom_comp_tensorHom := fun f g h k =>
    Hom.ext (mul_kronecker_mul h.mat f.mat k.mat g.mat).symm)
  (associator_naturality := fun f g h => Hom.ext (lin_naturality
    (prodAssoc _ _ _) (prodAssoc _ _ _) ((f.mat ⊗ₖ g.mat) ⊗ₖ h.mat)
    (f.mat ⊗ₖ (g.mat ⊗ₖ h.mat)) fun _ _ => mul_assoc _ _ _))
  (leftUnitor_naturality := fun f => Hom.ext (lin_naturality
    (punitProd _) (punitProd _) ((1 : Matrix Unit Unit R) ⊗ₖ f.mat) f.mat
    fun ⟨_,_⟩ ⟨_,_⟩ => by simp))
  (rightUnitor_naturality := fun f => Hom.ext (lin_naturality
    (prodPUnit _) (prodPUnit _) (f.mat ⊗ₖ (1 : Matrix Unit Unit R)) f.mat
    fun ⟨_,_⟩ ⟨_,_⟩ => by simp))
  (pentagon := fun _ _ _ _ => Hom.ext (by
    simp only [comp_mat, tensor_mat, id_mat, assoc_mat, lin_kron_one, one_kron_lin, lin_comp]
    rfl))
  (triangle := fun _ _ => Hom.ext (by
    simp only [comp_mat, tensor_mat, id_mat, assoc_mat, left_mat, right_mat,
      lin_kron_one, one_kron_lin, lin_comp]
    rfl))

instance : SymmetricCategory (System M R σ) where
  braiding := swap
  braiding_naturality_left f Z := Hom.ext (lin_naturality (prodComm _ _) (prodComm _ _)
    (f.mat ⊗ₖ (1 : Matrix Z.I Z.I R)) ((1 : Matrix Z.I Z.I R) ⊗ₖ f.mat)
    fun _ _ => mul_comm _ _)
  braiding_naturality_right X _ _ f := Hom.ext (lin_naturality (prodComm _ _) (prodComm _ _)
    ((1 : Matrix X.I X.I R) ⊗ₖ f.mat) (f.mat ⊗ₖ (1 : Matrix X.I X.I R))
    fun _ _ => mul_comm _ _)
  hexagon_forward _ _ _ := Hom.ext (by
    simp only [comp_mat, wl_mat, wr_mat, assoc_mat, swap_mat, lin_kron_one, one_kron_lin, lin_comp]
    rfl)
  hexagon_reverse _ _ _ := Hom.ext (by
    simp only [comp_mat, wl_mat, wr_mat, assoc_inv_mat, swap_mat, lin_kron_one, one_kron_lin, lin_comp]
    rfl)
  symmetry _ _ := Hom.ext (by simp only [comp_mat, swap_mat, lin_comp]; rfl)

end System
end ArithmeticTensor.FiniteFree
