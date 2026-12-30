module

public import ArithmeticTensor.ScalingSlopes

/-!
# The stalk at an embedded subgroup (page 4)

A section at the positive real label r gives the germ t ↦ s(rt) at 1.
Each integral slope k becomes kr. The stalk character evaluates the
resulting germ at 1, and inclusions of subgroups act by inclusion of germs.
-/

@[expose] public section

open CategoryTheory Filter Topology
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite.Embedded

variable (S : Embedded)

/-- Rescaling a global chart yields a germ whose slopes belong to S. -/
def scaled (x : S.model.H.Positive) : charts →+* slopeGerms S.val where
  toFun g := ⟨((fun t => g.val (S.model.place x * t)) : Ray → TropicalReal),
    _, SlopeChart.of_chart g.property (S.place_mem x), rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem scaled_val (x : S.model.H.Positive) (g : charts) :
    (S.scaled x g).val = (↑(fun t : Ray => g.val (S.model.place x * t)) : AtOne) := rfl

def presentation : S.model.Presentation (slopeGerms S.val) where
  send := S.scaled
  rescale_eq x n g := by
    apply Subtype.ext
    rw [scaled_val, scaled_val]
    apply congrArg (fun f : Ray → TropicalReal => (f : AtOne))
    funext t
    rw [scale_times]
    rfl
  eq_iff x f g := by
    rw [← Subtype.val_inj, scaled_val, scaled_val, Germ.coe_eq]
    simpa only [mul_one] using rescale_eq_iff (S.place_pos x).ne' 1 f.val g.val
  onto := by
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨x, f, rfl⟩ := S.integral_chart hg
    exact ⟨x, f, rfl⟩

/-- The first of the two scalar stalk isomorphisms on page 4. -/
def stalkEquiv : S.model.stalk scalars.obj ≃+* slopeGerms S.val :=
  S.presentation.equiv

theorem stalkEquiv_stage (x : S.model.H.Positive) (g : charts) :
    S.stalkEquiv (S.model.stage x g) = S.scaled x g :=
  S.presentation.equiv_stage x g

/-- One may extend a local section arbitrarily off its domain. The
neighborhood germ at 1 is independent of the extension. -/
theorem stalkEquiv_germ {U : Domain} (x : S.model.fiber.obj U) (s : functions U)
    (F : Ray → TropicalReal) (hF : ∀ y : U.opens, F y.val = s.val y) :
    (S.stalkEquiv (S.model.scalarGerm x s)).val =
      (↑(fun t : Ray => F (S.model.place x.val * t)) : AtOne) := by
  obtain ⟨V, g, hx, hg, h⟩ := s.property (S.model.atLabel x)
  rw [S.model.stage_local x s ⟨g, hg⟩ V hx h, stalkEquiv_stage, scaled_val, Germ.coe_eq]
  apply (rescale_eq_iff (S.place_pos x.val).ne' 1 g F).mpr
  rw [mul_one]
  exact Filter.mem_of_superset
    ((meet U V).opens.isOpen.mem_nhds (show S.model.place x.val ∈ (meet U V).opens from
      ⟨x.property, hx⟩)) fun t ht =>
      (h ⟨t, ht.1⟩ ht.2).symm.trans (hF ⟨t, ht.1⟩).symm

theorem stalkEquiv_affine (x : S.model.H.Positive) (a : ℝ) (k : ℤ) :
    (S.stalkEquiv (S.model.stage x ⟨affine a k, Chart.line a k⟩)).val =
      (↑(line a (k * (S.model.place x : ℝ))) : AtOne) := by
  rw [stalkEquiv_stage, scaled_val]
  exact congrArg (fun f : Ray → TropicalReal => (f : AtOne)) (affine_scale a k _)

theorem atOne_stalkEquiv (s : S.model.stalk scalars.obj) :
    atOne S.val (S.stalkEquiv s) = S.model.character s := by
  obtain ⟨x, g, rfl⟩ := S.model.stage_cases s
  rw [stalkEquiv_stage, Model.character_stage]
  change g.val (S.model.place x * 1) = g.val (S.model.place x)
  rw [mul_one]

/-- A map of embedded points does not change the germ as a function. -/
theorem stalkEquiv_natural (T : Embedded) (i : S ⟶ T) (s : S.model.stalk scalars.obj) :
    (T.stalkEquiv ((S.inverseImageHom T i).app scalars.obj s)).val = (S.stalkEquiv s).val := by
  obtain ⟨x, g, rfl⟩ := S.model.stage_cases s
  let f : S.model ⟶ T.model := positivePoints.map i
  change (T.stalkEquiv ((Model.fibers.map f).app scalars.obj (S.model.stage x g))).val = _
  rw [Model.map_stage, stalkEquiv_stage, stalkEquiv_stage, scaled_val, scaled_val, f.place_eq]

end ArithmeticTensor.ScalingSite.Embedded
