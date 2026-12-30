module

public import ArithmeticTensor.PointTensor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Comparison with Mathlib monoidal natural transformations

A presentation records a chosen monoidal structure on the internal
semimodules by the ordinary formulas for unit and pure tensors. The
strong monoidal structure on every evaluated fiber is then a theorem.
The intrinsic reconstruction itself is independent of this choice.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v

namespace ArithmeticTensor.Topos

variable {C : Type v} [Category.{u} C] [HasFiniteLimits C] {O : Scalars C}
  {R : Type u} [CommSemiring R]

open MonoidalCategory
open scoped TensorProduct

/-- A presentation of the internal tensor product in a monoidal category.
These conditions only concern internal semimodules, before taking points. -/
class TensorPresentation (O : Scalars C) [MonoidalCategory (SMod O)] where
  e : unit O ≅ 𝟙_ (SMod O)
  pure (M N : SMod O) : Pairing M N (M ⊗ N)
  universal (M N : SMod O) : (pure M N).Universal
  map_left {M N : SMod O} (f : M ⟶ N) (H : SMod O) {U : C} (a : U ⟶ M.obj) (b : U ⟶ H.obj) :
    (pure M H).app U a b ≫ (f ▷ H).hom = (pure N H).app U (a ≫ f.hom) b
  map_right (H : SMod O) {M N : SMod O} (f : M ⟶ N) {U : C} (a : U ⟶ H.obj) (b : U ⟶ M.obj) :
    (pure H M).app U a b ≫ (H ◁ f).hom = (pure H N).app U a (b ≫ f.hom)
  assoc (M N H : SMod O) {U : C} (a : U ⟶ M.obj) (b : U ⟶ N.obj) (c : U ⟶ H.obj) :
    (pure (M ⊗ N) H).app U ((pure M N).app U a b) c ≫ (α_ M N H).hom.hom =
      (pure M (N ⊗ H)).app U a ((pure N H).app U b c)
  left (M : SMod O) {U : C} (a : U ⟶ M.obj) :
    (pure (𝟙_ (SMod O)) M).app U ((1 : U ⟶ O.obj) ≫ e.hom.hom) a ≫ (λ_ M).hom.hom = a
  right (M : SMod O) {U : C} (a : U ⟶ M.obj) :
    (pure M (𝟙_ (SMod O))).app U a ((1 : U ⟶ O.obj) ≫ e.hom.hom) ≫ (ρ_ M).hom.hom = a

/-- In a braided presentation the braiding interchanges pure tensors. -/
class TensorSymmetry (O : Scalars C) [MonoidalCategory (SMod O)] [T : TensorPresentation O]
    [BraidedCategory (SMod O)] : Prop where
  swap (M N : SMod O) {U : C} (a : U ⟶ M.obj) (b : U ⟶ N.obj) :
    (T.pure M N).app U a b ≫ (β_ M N).hom.hom = (T.pure N M).app U b a

namespace Point

variable {p q : Point O R} {M N : SMod O}

theorem tensor_ext {V : Type u} [AddCommMonoid V] [Module R V]
    {f g : p.fiber M ⊗[R] p.fiber N →ₗ[R] V}
    (h : ∀ m n, f (p.germ M m ⊗ₜ[R] p.germ N n) = g (p.germ M m ⊗ₜ[R] p.germ N n)) :
    f = g := by
  apply TensorProduct.ext
  apply fiber_ext
  intro m
  apply fiber_ext
  intro n
  exact h m n

theorem unitEquiv_symm_one (p : Point O R) : p.unitEquiv.symm 1 = p.unitVec := by
  apply p.unitEquiv.symm_apply_eq.mpr
  change 1 = p.unitEval (p.germ (unit O) (1 : p.inv.obj O.obj))
  rw [unitEval_germ, map_one]

theorem fiberMap_unit (p : Point O R) {X : C} (t : p.inv.obj X) {L : SMod O}
    (f : unit O ⟶ L) :
    p.fiberMap f p.unitVec = p.germ L (p.inv.map ((1 : X ⟶ O.obj) ≫ f.hom) t) := by
  have h : p.inv.map ((1 : X ⟶ O.obj) ≫ f.hom) t =
      p.inv.map f.hom (1 : p.inv.obj O.obj) := by
    exact (p.inv.map_comp_apply (1 : X ⟶ O.obj) f.hom t).trans
      (congrArg (fun a : p.inv.obj O.obj => p.inv.map f.hom a) (Scalars.eval_one p.inv O t))
  exact (fiberMap_germ f (1 : p.inv.obj O.obj)).trans (congrArg (p.germ L) h.symm)

variable [MonoidalCategory (SMod O)] [T : TensorPresentation O]

def omegaCore (p : Point O R) : p.omega.CoreMonoidal where
  εIso := p.unitEquiv.symm.toModuleIsoₛ ≪≫ p.omega.mapIso T.e
  μIso M N := (Pairing.Universal.comparison (T.universal M N) p).toModuleIsoₛ
  μIso_hom_natural_left {M N} f H := by
    apply SemimoduleCat.hom_ext
    apply tensor_ext (M := M) (N := H) (p := p)
    intro m n
    change (T.pure N H).eval p (p.fiberMap f (p.germ M m)) (p.germ H n) =
      p.fiberMap (f ▷ H) ((T.pure M H).eval p (p.germ M m) (p.germ H n))
    obtain ⟨U, t, a, b, rfl, rfl⟩ := samples₂ p.inv m n
    rw [fiberMap_germ, ← p.inv.map_comp_apply, Pairing.eval_germ, Pairing.eval_germ,
      Pairing.act_map, Pairing.act_map, fiberMap_germ, ← p.inv.map_comp_apply, T.map_left]
  μIso_hom_natural_right {M N} H f := by
    apply SemimoduleCat.hom_ext
    apply tensor_ext (M := H) (N := M) (p := p)
    intro n m
    change (T.pure H N).eval p (p.germ H n) (p.fiberMap f (p.germ M m)) =
      p.fiberMap (H ◁ f) ((T.pure H M).eval p (p.germ H n) (p.germ M m))
    obtain ⟨U, t, a, b, rfl, rfl⟩ := samples₂ p.inv n m
    rw [fiberMap_germ, ← p.inv.map_comp_apply, Pairing.eval_germ, Pairing.eval_germ,
      Pairing.act_map, Pairing.act_map, fiberMap_germ, ← p.inv.map_comp_apply, T.map_right]
  associativity M N H := by
    apply SemimoduleCat.hom_ext
    apply TensorProduct.ext
    apply tensor_ext (M := M) (N := N) (p := p)
    intro x y
    apply fiber_ext (M := H) (p := p)
    intro z
    change p.fiberMap (α_ M N H).hom
        ((T.pure (M ⊗ N) H).eval p ((T.pure M N).eval p (p.germ M x) (p.germ N y)) (p.germ H z)) =
      (T.pure M (N ⊗ H)).eval p (p.germ M x) ((T.pure N H).eval p (p.germ N y) (p.germ H z))
    obtain ⟨U, t, a, b, c, rfl, rfl, rfl⟩ := samples₃ p.inv x y z
    simp only [Pairing.eval_germ, Pairing.act_map, fiberMap_germ, ← p.inv.map_comp_apply, T.assoc]
  left_unitality M := by
    apply SemimoduleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext_ring
    apply fiber_ext (M := M) (p := p)
    intro x
    change (1 : R) • p.germ M x = p.fiberMap (λ_ M).hom
      ((T.pure _ M).eval p (p.fiberMap T.e.hom (p.unitEquiv.symm 1)) (p.germ M x))
    rw [one_smul, unitEquiv_symm_one, fiberMap_unit p x, Pairing.eval_germ, fiberMap_germ]
    have h := (T.pure _ M).act_map p.inv x ((1 : M.obj ⟶ O.obj) ≫ T.e.hom.hom) (𝟙 M.obj)
    rw [p.inv.map_id, types_id_apply] at h
    rw [h, ← p.inv.map_comp_apply, T.left, p.inv.map_id, types_id_apply]
  right_unitality M := by
    apply SemimoduleCat.hom_ext
    apply TensorProduct.ext
    apply fiber_ext (M := M) (p := p)
    intro x
    apply LinearMap.ext_ring
    change (1 : R) • p.germ M x = p.fiberMap (ρ_ M).hom
      ((T.pure M _).eval p (p.germ M x) (p.fiberMap T.e.hom (p.unitEquiv.symm 1)))
    rw [one_smul, unitEquiv_symm_one, fiberMap_unit p x, Pairing.eval_germ, fiberMap_germ]
    have h := (T.pure M _).act_map p.inv x (𝟙 M.obj) ((1 : M.obj ⟶ O.obj) ≫ T.e.hom.hom)
    rw [p.inv.map_id, types_id_apply] at h
    rw [h, ← p.inv.map_comp_apply, T.right, p.inv.map_id, types_id_apply]

instance (p : Point O R) : p.omega.Monoidal := p.omegaCore.toMonoidal

instance (p : Point O R) [BraidedCategory (SMod O)] [TensorSymmetry O] : p.omega.Braided where
  braided M N := by
    apply SemimoduleCat.hom_ext
    apply tensor_ext (M := M) (N := N) (p := p)
    intro m n
    change p.fiberMap (β_ M N).hom ((T.pure M N).eval p (p.germ M m) (p.germ N n)) =
      (T.pure N M).eval p (p.germ N n) (p.germ M m)
    obtain ⟨U, t, a, b, rfl, rfl⟩ := samples₂ p.inv m n
    rw [Pairing.eval_germ, Pairing.eval_germ, Pairing.act_map, Pairing.act_map, fiberMap_germ,
      ← p.inv.map_comp_apply, TensorSymmetry.swap]

/-- The intrinsic and Mathlib definitions agree for every presentation. -/
theorem isTensor_iff_isMonoidal (η : p.omega ≅ q.omega) :
    IsTensor η ↔ η.hom.IsMonoidal := by
  have hunit : component η.hom _ (p.fiberMap T.e.hom (p.unitEquiv.symm 1)) =
      q.fiberMap T.e.hom (q.unitEquiv.symm 1) ↔ Unital η := by
    rw [unitEquiv_symm_one, unitEquiv_symm_one, natural]
    exact (q.omega.mapIso T.e).toLinearEquivₛ.injective.eq_iff
  constructor
  · intro h
    constructor
    · apply SemimoduleCat.hom_ext
      apply LinearMap.ext_ring
      exact hunit.mpr h.unit
    · intro M N
      apply SemimoduleCat.hom_ext
      apply TensorProduct.ext
      apply LinearMap.ext
      intro v
      apply LinearMap.ext
      intro w
      exact h.pair (T.pure M N) v w
  · intro h
    constructor
    · apply hunit.mp
      exact congrArg (fun f : SemimoduleCat.of R R ⟶ q.fiber (𝟙_ (SMod O)) => f.hom 1) h.unit
    · intro M N H δ v w
      obtain ⟨f, hf, _⟩ := T.universal M N δ
      have he : component η.hom (M ⊗ N) ((T.pure M N).eval p v w) =
          (T.pure M N).eval q (component η.hom M v) (component η.hom N w) :=
        LinearMap.congr_fun (congrArg SemimoduleCat.Hom.hom (h.tensor M N)) (v ⊗ₜ[R] w)
      rw [← Pairing.factor_eval hf, natural, he, Pairing.factor_eval hf]

/-- The page 5 comparison with Mathlib's monoidal natural isomorphisms. -/
def monoidalReconstruction [Nontrivial R] [NoZeroDivisors R] (p q : Point O R)
    (idem : ∀ a : R, a + a = a) :
    {η : p.omega ≅ q.omega // η.hom.IsMonoidal} ≃ Arrow p q :=
  (Equiv.subtypeEquivRight (fun η => (isTensor_iff_isMonoidal η).symm)).trans
    (reconstruction p q idem)

end Point
end ArithmeticTensor.Topos
