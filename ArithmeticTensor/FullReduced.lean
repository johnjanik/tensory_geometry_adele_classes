module

public import ArithmeticTensor.AbelianGrowth
public import ArithmeticTensor.RegularNorm

/-!
# Full and reduced crossed products for discrete abelian actions

The regular norm bounds every coefficient. For a finite sum, apply
this bound to successive star squares and count the possible group
labels. Commutativity of G makes their number polynomial in the word
length. Taking the limit gives equality of the norms, first on finite
sums and then on the completion.
-/

@[expose] public section

open scoped ZeroAtInfty ENNReal CStarAlgebra
noncomputable section
universe u v

namespace ArithmeticTensor.Crossed

variable (G : Type u) (X : Type v) [CommGroup G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

open scoped Pointwise
variable {G X}

theorem norm_reduction_polynomial (p : G →₀ C₀(X, ℂ)) :
    ‖reduction G X (polynomial p)‖ = ‖polynomial p‖ := by
  classical
  let s := p.support ∪ p.support⁻¹
  have hs : s⁻¹ = s := by
    ext g
    simp only [s, Finset.mem_inv', Finset.mem_union, inv_inv, or_comm]
  have hp : Supported s (polynomial p) := ⟨p, Finset.subset_union_left, rfl⟩
  refine le_antisymm (reduction_contract _) (le_of_dyadic_bound (norm_nonneg _) s.card ?_)
  intro k
  apply (hp.dyadic_bound hs k).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
  exact_mod_cast card_products_le s (2 ^ k)

/-- Equality of the full and reduced norms on the completion. -/
theorem norm_reduction (a : Full G X) : ‖reduction G X a‖ = ‖a‖ :=
  polynomial_dense.induction_on a
    (isClosed_eq (map_continuous (reduction G X)).norm continuous_norm)
    norm_reduction_polynomial

/-- The regular representations alone compute the universal norm. -/
theorem regular_norm (a : Full G X) :
    ‖a‖ = ⨆ x : X, ‖(Orbit.regular G x).integrated a‖ :=
  (norm_reduction a).symm.trans (Reduced.norm_eq _)

/-- Joint faithfulness of all the source fiber representations. -/
theorem regular_ext {a b : Full G X}
    (h : ∀ x : X, (Orbit.regular G x).integrated a = (Orbit.regular G x).integrated b) :
    a = b := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [regular_norm]
  simp only [map_sub, h, sub_self, norm_zero, Real.iSup_const_zero]

variable (G X)

theorem reduction_isometry : Isometry (reduction G X) :=
  AddMonoidHomClass.isometry_of_norm _ norm_reduction

theorem reduction_bijective : Function.Bijective (reduction G X) := by
  have hi := reduction_isometry G X
  refine ⟨hi.injective, fun b => ?_⟩
  have hb := reduction_dense b
  rw [hi.isClosedEmbedding.isClosed_range.closure_eq] at hb
  exact hb

/-- The canonical isometric complex star algebra equivalence. -/
def fullReducedEquiv : Full G X ≃⋆ₐ[ℂ] Reduced G X :=
  StarAlgEquiv.ofBijective (reduction G X) (reduction_bijective G X)

variable {G X}

@[simp] theorem fullReducedEquiv_apply (a : Full G X) :
    fullReducedEquiv G X a = reduction G X a := rfl

@[simp] theorem fullReducedEquiv_symm_reduction (a : Full G X) :
    (fullReducedEquiv G X).symm (reduction G X a) = a :=
  (fullReducedEquiv G X).symm_apply_apply a

theorem fullReducedEquiv_monomial (g : G) (f : C₀(X, ℂ)) (x : X)
    (ξ : Orbit.Space G) (j : G) :
    Reduced.eval x (fullReducedEquiv G X (monomial g f)) ξ j =
      f (j • x) * ξ (g⁻¹ * j) := rfl

end ArithmeticTensor.Crossed
