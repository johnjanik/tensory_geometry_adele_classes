module

public import ArithmeticTensor.FunctionReconstruction
public import ArithmeticTensor.MarkedTensor

/-!
# Tensor automorphism groups on the full function-field quotient

Use composition of natural automorphisms for the group structure. The
product formula for the reconstructed multiplier gives an isomorphism
of groups with the stabilizer, including the full group at zero.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.FunctionAdeles

open ESheaf

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

def adeleIsotropy (a : AdeleRing F K) :
    TensorAut (adeleScalars F K) a ≃* ↥(MulAction.stabilizer Kˣ a) where
  toFun η :=
    let k := adeleReconstruction a a (tensorIsoOfAut η)
    ⟨k.val, k.property⟩
  invFun k := Aut.of ((Groupoid.isoEquivHom (⟨a⟩ : FiberPoint (adeleScalars F K)) ⟨a⟩).symm
    (show TensorIso (adeleScalars F K) a a from (adeleReconstruction a a).symm ⟨k.val, k.property⟩))
  left_inv η := tensorIsoOfAut_injective _ _
    ((adeleReconstruction a a).symm_apply_apply (tensorIsoOfAut η))
  right_inv k := Subtype.ext (congrArg Subtype.val
    ((adeleReconstruction a a).apply_symm_apply ⟨k.val, k.property⟩))
  map_mul' η θ := Subtype.ext (adeleReconstruction_comp (tensorIsoOfAut θ) (tensorIsoOfAut η))

variable (F K)

def adeleAutZeroMulEquiv : TensorAut (adeleScalars F K) 0 ≃* Kˣ :=
  (adeleIsotropy 0).trans
    ((MulEquiv.subgroupCongr (adele_stabilizer_zero F K)).trans Subgroup.topEquiv)

/-- The group at the origin in Mathlib's monoidal functor interface. -/
def monoidalAutZero (L : Type) [Field L] [Algebra F L]
    [Algebra (RatFunc F) L] [IsScalarTower F (RatFunc F) L] [FunctionField F L] :
    ↥(FiniteFree.monoidalAut (adeleFiber (0 : AdeleRing F L))) ≃* Lˣ :=
  (monoidalAutEquiv (adeleScalars F L) 0).symm.trans (adeleAutZeroMulEquiv F L)

variable {F K}

theorem tensorAut_eq_one {a : AdeleRing F K} (ha : a ≠ 0)
    (η : TensorAut (adeleScalars F K) a) : η = 1 :=
  tensorIsoOfAut_injective _ _ ((adeleAutSubsingleton ha).elim _ _)

end ArithmeticTensor.FunctionAdeles
