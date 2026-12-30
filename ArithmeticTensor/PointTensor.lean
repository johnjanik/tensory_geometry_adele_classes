module

public import ArithmeticTensor.PointPairing

/-!
# Inverse image and internal tensor products

For *any* presentation of an internal tensor product by its universal
bilinear map, construct the tensor comparison isomorphism on evaluated
fibers. A direct-image argument proves the universal property after
evaluation. This does not require a conservative family of points.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v

namespace ArithmeticTensor.Topos

variable {C : Type v} [Category.{u} C] [HasFiniteLimits C] {O : Scalars C}
  {R : Type u} [CommSemiring R]

open scoped TensorProduct
open Point
variable {M N H T : SMod O} {p q : Point O R}
  {V : Type u} [AddCommMonoid V] [Module R V]

namespace Pairing

/-- The internal universal property of a tensor product. -/
def Universal (β : Pairing M N T) : Prop :=
  ∀ {H : SMod O} (δ : Pairing M N H), ∃! f : T ⟶ H,
    ∀ (U : C) (a : U ⟶ M.obj) (b : U ⟶ N.obj), β.app U a b ≫ f.hom = δ.app U a b

/-- A bilinear map out of two fibers gives an internal pairing with
values in the direct image of its target. -/
def transpose₂ (L : p.fiber M →ₗ[R] p.fiber N →ₗ[R] V) : Pairing M N (p.star V) where
  app U :=
    { toFun := fun a =>
        { toFun := fun b => (p.read V U).symm
            (fun t => L (p.germ M (p.inv.map a t)) (p.germ N (p.inv.map b t)))
          map_add' := by
            intro x y
            apply (p.read V U).injective
            funext t
            simp only [read_add, Equiv.apply_symm_apply, SMod.eval_add, map_add]
          map_smul' := by
            intro r y
            apply (p.read V U).injective
            funext t
            simp only [RingHom.id_apply, read_smul, Equiv.apply_symm_apply,
              SMod.eval_smul, map_smulₛₗ] }
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro b
        apply (p.read V U).injective
        funext t
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          read_add, Equiv.apply_symm_apply, SMod.eval_add, map_add]
      map_smul' := by
        intro r y
        apply LinearMap.ext
        intro b
        apply (p.read V U).injective
        funext t
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          read_smul, Equiv.apply_symm_apply, SMod.eval_smul, map_smulₛₗ] }
  pre {U W} k a b := by
    apply (p.read V W).injective
    funext t
    simp only [LinearMap.coe_mk, AddHom.coe_mk, read_pre, Equiv.apply_symm_apply,
      p.inv.map_comp_apply]

theorem read_transpose₂ (L : p.fiber M →ₗ[R] p.fiber N →ₗ[R] V)
    {U : C} (a : U ⟶ M.obj) (b : U ⟶ N.obj) (t : p.inv.obj U) :
    p.read V U ((transpose₂ L).app U a b) t =
      L (p.germ M (p.inv.map a t)) (p.germ N (p.inv.map b t)) :=
  congrFun ((p.read V U).apply_symm_apply
    (fun s => L (p.germ M (p.inv.map a s)) (p.germ N (p.inv.map b s)))) t

variable {β : Pairing M N T}

theorem factor_eval {δ : Pairing M N H} {f : T ⟶ H}
    (hf : ∀ (U : C) (a : U ⟶ M.obj) (b : U ⟶ N.obj), β.app U a b ≫ f.hom = δ.app U a b)
    (v : p.fiber M) (w : p.fiber N) :
    p.fiberMap f (β.eval p v w) = δ.eval p v w := by
  have h : (β.eval p).compr₂ (p.fiberMap f) = δ.eval p := by
    apply fiber_ext
    intro x
    apply fiber_ext
    intro y
    change p.fiberMap f (β.eval p (p.germ M x) (p.germ N y)) = _
    rw [eval_germ, eval_germ, fiberMap_germ]
    obtain ⟨U, t, a, b, rfl, rfl⟩ := samples₂ p.inv x y
    rw [act_map, act_map, ← p.inv.map_comp_apply, hf]
  exact LinearMap.congr_fun (LinearMap.congr_fun h v) w

/-- Images of pure tensors span the fiber of any internal tensor product. -/
theorem Universal.ext (hβ : β.Universal) {f g : p.fiber T →ₗ[R] V}
    (h : ∀ v w, f (β.eval p v w) = g (β.eval p v w)) : f = g := by
  let L := (β.eval p).compr₂ f
  have he (k : p.fiber T →ₗ[R] V) (hk : ∀ v w, f (β.eval p v w) = k (β.eval p v w))
      (U : C) (a : U ⟶ M.obj) (b : U ⟶ N.obj) :
      β.app U a b ≫ (transpose k).hom = (transpose₂ L).app U a b := by
    apply (p.read V U).injective
    funext t
    rw [read_pre, read_transpose₂]
    change p.read V T.obj ((p.read V T.obj).symm (fun x => k (p.germ T x)))
        (p.inv.map (β.app U a b) t) =
      f (β.eval p (p.germ M (p.inv.map a t)) (p.germ N (p.inv.map b t)))
    rw [Equiv.apply_symm_apply, hk, eval_germ, act_map]
  have heq := (hβ (transpose₂ L)).unique (he f fun _ _ => rfl) (he g h)
  apply LinearMap.ext
  intro v
  rw [← evaluate_transpose f v, ← evaluate_transpose g v, heq]


/-- Lift a bilinear map of fibers through the fiber of the representing object. -/
def Universal.lift (hβ : β.Universal) (L : p.fiber M →ₗ[R] p.fiber N →ₗ[R] V) :
    p.fiber T →ₗ[R] V :=
  (p.evaluate V).comp (p.fiberMap (hβ (transpose₂ L)).exists.choose)

theorem Universal.lift_eval (hβ : β.Universal) (L : p.fiber M →ₗ[R] p.fiber N →ₗ[R] V)
    (v : p.fiber M) (w : p.fiber N) :
    hβ.lift L (β.eval p v w) = L v w := by
  have h : ((transpose₂ L).eval p).compr₂ (p.evaluate V) = L := by
    apply fiber_ext
    intro x
    apply fiber_ext
    intro y
    change p.evaluate V ((transpose₂ L).eval p (p.germ M x) (p.germ N y)) = _
    obtain ⟨U, t, a, b, rfl, rfl⟩ := samples₂ p.inv x y
    rw [eval_germ, act_map, evaluate_germ, read_transpose₂]
  unfold lift
  rw [LinearMap.comp_apply, factor_eval (hβ (transpose₂ L)).exists.choose_spec]
  exact LinearMap.congr_fun (LinearMap.congr_fun h v) w

/-- Extension along a character preserves any internal tensor product. -/
def Universal.comparison (hβ : β.Universal) (p : Point O R) :
    p.fiber M ⊗[R] p.fiber N ≃ₗ[R] p.fiber T := by
  apply LinearEquiv.ofLinearMap (TensorProduct.lift (β.eval p))
    (hβ.lift (TensorProduct.mk R (p.fiber M) (p.fiber N)))
  · apply hβ.ext
    intro v w
    rw [LinearMap.comp_apply, hβ.lift_eval, LinearMap.id_apply]
    rfl
  · apply TensorProduct.ext
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    exact hβ.lift_eval _ v w

theorem Universal.comparison_tmul (hβ : β.Universal) (v : p.fiber M) (w : p.fiber N) :
    hβ.comparison p (v ⊗ₜ[R] w) = β.eval p v w := rfl

end Pairing

namespace Point

/-- The comparison square, independent of any choice of tensor products. -/
def TensorSquare (η : p.omega ≅ q.omega) : Prop :=
  ∀ {M N T : SMod O} {β : Pairing M N T} (hβ : β.Universal),
    (component η.hom T).comp (hβ.comparison p).toLinearMap =
      (hβ.comparison q).toLinearMap.comp
        (TensorProduct.map (component η.hom M) (component η.hom N))

theorem IsTensor.square {η : p.omega ≅ q.omega} (h : IsTensor η) : TensorSquare η := by
  intro M N T β hβ
  apply TensorProduct.ext
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  exact h.pair β v w

/-- Whenever tensor products exist, the intrinsic definition is exactly
the unit and tensor squares, for any commutative coefficient semiring. -/
theorem isTensor_iff_square
    (rep : ∀ M N : SMod O, ∃ (T : SMod O) (β : Pairing M N T), β.Universal)
    (η : p.omega ≅ q.omega) : IsTensor η ↔ Unital η ∧ TensorSquare η := by
  constructor
  · exact fun h => ⟨h.unit, h.square⟩
  rintro ⟨hu, hs⟩
  refine ⟨hu, ?_⟩
  intro M N H δ v w
  obtain ⟨T, β, hβ⟩ := rep M N
  obtain ⟨f, hf, _⟩ := hβ δ
  have he : component η.hom T (β.eval p v w) =
      β.eval q (component η.hom M v) (component η.hom N w) :=
    LinearMap.congr_fun (hs hβ) (v ⊗ₜ[R] w)
  rw [← Pairing.factor_eval hf, natural, he, Pairing.factor_eval hf]

/-- The tensor-square version for tropical coefficients needs no
representability hypothesis. Unitality already forces all squares. -/
def squareReconstruction [Nontrivial R] [NoZeroDivisors R] (p q : Point O R)
    (idem : ∀ a : R, a + a = a) :
    {η : p.omega ≅ q.omega // Unital η ∧ TensorSquare η} ≃ Arrow p q :=
  (Equiv.subtypeEquivRight (fun η =>
    show Unital η ∧ TensorSquare η ↔ IsTensor η from
      ⟨fun h => (isTensor_iff_unital idem η).mpr h.1, fun h => ⟨h.unit, h.square⟩⟩)).trans
        (reconstruction p q idem)

end Point
end ArithmeticTensor.Topos
