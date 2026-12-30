module

public import ArithmeticTensor.Tropical
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Lattice

/-!
# Order topology on the max-plus semiring

Exponentiating identifies the tropical line with the nonnegative reals,
taking minus infinity to zero. This also proves continuity of tropical
multiplication at the boundary.
-/

@[expose] public section

open MaxTropical
open scoped NNReal
noncomputable section

namespace ArithmeticTensor

scoped instance tropicalTopology : TopologicalSpace TropicalReal :=
  Preorder.topology TropicalReal

scoped instance tropicalOrderTopology : OrderTopology TropicalReal := ⟨rfl⟩

scoped instance tropicalContinuousAdd : ContinuousAdd TropicalReal := ⟨continuous_max⟩

def expBot : WithBot ℝ → ℝ≥0 :=
  WithBot.recBotCoe 0 (fun a => ⟨Real.exp a, (Real.exp_pos a).le⟩)

theorem expBot_strict : StrictMono expBot := by
  intro a b h
  induction a using WithBot.recBotCoe <;> induction b using WithBot.recBotCoe
  · exact (lt_irrefl _ h).elim
  · exact NNReal.coe_pos.mp (Real.exp_pos _)
  · exact (not_lt_bot h).elim
  · exact Real.exp_lt_exp.mpr (WithBot.coe_lt_coe.mp h)

theorem expBot_surjective : Function.Surjective expBot := by
  intro a
  by_cases ha : a = 0
  · exact ⟨⊥, ha.symm⟩
  · exact ⟨↑(Real.log (a : ℝ)), NNReal.eq (Real.exp_log
      (NNReal.coe_pos.mpr (pos_of_ne_zero ha)))⟩

theorem expBot_add (a b : WithBot ℝ) : expBot (a + b) = expBot a * expBot b := by
  induction a using WithBot.recBotCoe with
  | bot => rw [WithBot.bot_add]; change (0 : ℝ≥0) = 0 * _; rw [zero_mul]
  | coe a =>
    induction b using WithBot.recBotCoe with
    | bot => rw [WithBot.add_bot]; change (0 : ℝ≥0) = _ * 0; rw [mul_zero]
    | coe b => exact NNReal.eq (Real.exp_add a b)

/-- The exponential order isomorphism, including the bottom element. -/
def tropicalExp : TropicalReal ≃o ℝ≥0 :=
  MaxTropical.tropOrderIso.symm.trans
    (StrictMono.orderIsoOfSurjective expBot expBot_strict expBot_surjective)

theorem tropicalExp_mul (a b : TropicalReal) :
    tropicalExp (a * b) = tropicalExp a * tropicalExp b :=
  expBot_add (untrop a) (untrop b)

scoped instance tropicalContinuousMul : ContinuousMul TropicalReal where
  continuous_mul := by
    apply tropicalExp.toHomeomorph.isEmbedding.continuous_iff.mpr
    change Continuous (fun p : TropicalReal × TropicalReal => tropicalExp (p.1 * p.2))
    simp only [tropicalExp_mul]
    exact (tropicalExp.continuous.comp continuous_fst).mul
      (tropicalExp.continuous.comp continuous_snd)

end ArithmeticTensor
