module

public import ArithmeticTensor.ScalingScalars
public import ArithmeticTensor.TropicalTopology

/-!
# Tropical constants and continuity on the Scaling Site

The exponential order isomorphism with the half-line equips tropical
scalars with their order topology. In particular, strict inequalities
between two sections hold on an open neighborhood whenever they hold at
a single point.
-/

@[expose] public section

open CategoryTheory MaxTropical
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite

theorem Chart.continuous {g : Ray → TropicalReal} (hg : Chart g) : Continuous g := by
  induction hg with
  | zero => exact (show Continuous (fun _ : Ray => (0 : TropicalReal)) from continuous_const)
  | line a k =>
    apply tropicalExp.toHomeomorph.isEmbedding.continuous_iff.mpr
    apply NNReal.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : Ray => Real.exp (a + (k : ℝ) * (x : ℝ)))
    exact Real.continuous_exp.comp (continuous_const.add (continuous_const.mul NNReal.continuous_coe))
  | sup _ _ h k => exact h.add k

theorem between {s t : TropicalReal} (h : s < t) : ∃ b, s < b ∧ b < t := by
  obtain ⟨r, h₁, h₂⟩ := exists_between (tropicalExp.strictMono h)
  obtain ⟨b, rfl⟩ := tropicalExp.surjective r
  exact ⟨b, tropicalExp.lt_iff_lt.mp h₁, tropicalExp.lt_iff_lt.mp h₂⟩

theorem chart_constant (b : TropicalReal) : Chart (fun _ => b) := by
  obtain ⟨t, rfl⟩ := (tropEquiv (R := WithBot ℝ)).surjective b
  cases t using WithBot.recBotCoe with
  | bot => exact Chart.zero
  | coe a =>
    have h : affine a 0 = fun _ => trop (a : WithBot ℝ) := by
      funext t
      simp [affine]
    change Chart (fun _ => trop (a : WithBot ℝ))
    rw [← h]
    exact Chart.line _ _

def constant (U : Domain) (b : TropicalReal) : functions U :=
  ⟨fun _ => b, fun _ => ⟨whole, _, trivial, chart_constant b, fun _ _ => rfl⟩⟩

def constantMap (b : TropicalReal) : scalars.obj ⟶ scalars.obj :=
  ObjectProperty.homMk {
    app := fun U => ↾fun _ => constant U.unop b
    naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }

theorem near_lt {U : Domain} (s t : functions U) (x : U.opens) (h : s.val x < t.val x) :
    ∃ V : Domain, x.val ∈ V.opens ∧ ∀ y : U.opens, y.val ∈ V.opens → s.val y < t.val y := by
  obtain ⟨V, f, hv, hf, he⟩ := s.property x
  obtain ⟨W, g, hw, hg, hk⟩ := t.property x
  let D : Domain := ⟨⟨{r | f r < g r}, isOpen_lt hf.continuous hg.continuous⟩⟩
  rw [he x hv, hk x hw] at h
  refine ⟨meet (meet V W) D, ⟨⟨hv, hw⟩, h⟩, ?_⟩
  intro y hy
  rw [he y hy.1.1, hk y hy.1.2]
  exact hy.2

end ArithmeticTensor.ScalingSite
