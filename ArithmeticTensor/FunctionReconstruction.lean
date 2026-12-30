module

public import ArithmeticTensor.FunctionAdeleRing
public import ArithmeticTensor.TropicalTopology
public import ArithmeticTensor.Transport
public import ArithmeticTensor.ContinuousScalars
public import ArithmeticTensor.MonoidalFiber
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Tensor reconstruction over a global function field

Pages 2–3 for a finite extension K of F(X), with F finite. We use every
place, including those over infinity, and every adèle, including nonunits.
The group Kˣ acts by continuous translations with its labels discrete.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.FunctionAdeles

open ESheaf

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]

/-- Multiplication arrows on the full restricted product. -/
abbrev AdeleGroupoid := ActionCategory Kˣ (AdeleRing F K)

/-- Continuous max-plus germs, with pullback by inverse multiplication. -/
abbrev adeleScalars := ContinuousScalars.base TropicalReal Kˣ (AdeleRing F K)

/-- All equivariant semimodule sheaves, including the regular object. -/
abbrev AdeleSheaf := ESheaf (adeleScalars F K)

theorem adele_stabilizer_zero : MulAction.stabilizer Kˣ (0 : AdeleRing F K) = ⊤ := by
  ext k
  simp [MulAction.mem_stabilizer_iff]

variable {F K}

theorem adele_stabilizer_of_ne_zero {a : AdeleRing F K} (ha : a ≠ 0) :
    MulAction.stabilizer Kˣ a = ⊥ :=
  Module.stabilizer_units_eq_bot_of_ne_zero K ha

/-- Page 2, evaluation after extension of scalars along the value of a germ. -/
abbrev adeleFiber (a : AdeleRing F K) := omega (adeleScalars F K) a

/-- On the regular coalgebra, the open subspaces detect the target. -/
def adeleTransportEquiv (a b : AdeleRing F K) :
    (ActionCategory.objEquiv Kˣ _ a ⟶ ActionCategory.objEquiv Kˣ _ b) ≃
      {T : (Kˣ →₀ TropicalReal) →ₗc[TropicalReal] (Kˣ →₀ TropicalReal) // IsTransport a b T} :=
  regularTransportEquiv TropicalReal Kˣ a b

/-- Page 3. Every tensor natural isomorphism arises from a unique field multiplier. -/
def adeleReconstruction (a b : AdeleRing F K) :
    TensorIso (adeleScalars F K) a b ≃ {k : Kˣ // k • a = b} :=
  (reconstruction (adeleScalars F K) MaxTropical.add_self a b).symm

theorem adeleReconstruction_apply {a b : AdeleRing F K}
    (η : TensorIso (adeleScalars F K) a b) (E : AdeleSheaf F K) (v : E.fiber a) :
    component η.val.hom E v =
      E.transport (adeleReconstruction a b η).val (adeleReconstruction a b η).property v := by
  have h := (adeleReconstruction a b).symm_apply_apply η
  exact congrArg (fun t : TensorIso (adeleScalars F K) a b => component t.val.hom E v) h.symm

/-- The label of a composite is the product in transport order. -/
theorem adeleReconstruction_comp {a b c : AdeleRing F K}
    (η : TensorIso (adeleScalars F K) a b) (θ : TensorIso (adeleScalars F K) b c) :
    (adeleReconstruction a c ⟨η.val ≪≫ θ.val, η.property.trans θ.property⟩).val =
      (adeleReconstruction b c θ).val * (adeleReconstruction a b η).val := by
  obtain ⟨⟨g, p⟩, rfl⟩ := (adeleReconstruction a b).symm.surjective η
  obtain ⟨⟨k, q⟩, rfl⟩ := (adeleReconstruction b c).symm.surjective θ
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h : (k * g) • a = c := by rw [mul_smul, p, q]
  apply congrArg Subtype.val (a₂ := (⟨k * g, h⟩ : {l : Kˣ // l • a = c}))
  apply (adeleReconstruction a c).symm.injective
  rw [Equiv.symm_apply_apply]
  exact Subtype.ext (Iso.ext (shift_mul (adeleScalars F K) g k p q))

variable (F K)

/-- Composition and identities are those of natural isomorphisms. -/
def adeleFiberGroupoidEquivalence :
    AdeleGroupoid F K ≌ FiberPoint (adeleScalars F K) :=
  reconstructionEquivalence (adeleScalars F K) MaxTropical.add_self

/-- Every field unit gives a different automorphism of the fiber at zero. -/
def adeleAutZero : TensorIso (adeleScalars F K) 0 0 ≃ Kˣ :=
  (adeleReconstruction 0 0).trans
    { toFun := Subtype.val
      invFun := fun k => ⟨k, smul_zero k⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {F K}

/-- A nonzero adèle can have vanishing components. It still has trivial isotropy. -/
theorem adeleAutSubsingleton {a : AdeleRing F K} (ha : a ≠ 0) :
    Subsingleton (TensorIso (adeleScalars F K) a a) := by
  have h (k : {k : Kˣ // k • a = a}) : k.val = 1 := by
    have hm : k.val ∈ MulAction.stabilizer Kˣ a := k.property
    rwa [adele_stabilizer_of_ne_zero ha, Subgroup.mem_bot] at hm
  constructor
  intro f g
  apply (adeleReconstruction a a).injective
  exact Subtype.ext ((h _).trans (h _).symm)

variable {L : Type} [Field L] [Algebra F L] [Algebra (RatFunc F) L]
  [IsScalarTower F (RatFunc F) L] [FunctionField F L]

/-- The same bijection using Mathlib's monoidal natural transformations. -/
def adeleMonoidalReconstruction (a b : AdeleRing F L) :
    {η : adeleFiber a ≅ adeleFiber b // η.hom.IsMonoidal} ≃ {k : Lˣ // k • a = b} :=
  monoidalReconstruction (adeleScalars F L) MaxTropical.add_self a b

theorem adeleMonoidalReconstruction_apply {a b : AdeleRing F L}
    (η : {η : adeleFiber a ≅ adeleFiber b // η.hom.IsMonoidal}) (E : AdeleSheaf F L)
    (z : E.fiber a) :
    η.val.hom.app E z = E.transport (adeleMonoidalReconstruction a b η).val
      (adeleMonoidalReconstruction a b η).property z :=
  adeleReconstruction_apply ⟨η.val, (isTensor_iff_isMonoidal _).mpr η.property⟩ E z

/-- A single field unit accounts for all components of a monoidal natural
isomorphism. The equality here is between natural isomorphisms themselves. -/
theorem existsUnique_multiplier {a b : AdeleRing F L} (η : adeleFiber a ≅ adeleFiber b)
    (hη : η.hom.IsMonoidal) :
    ∃! k : Lˣ, ∃ p : k • a = b, η = shiftIso (adeleScalars F L) k p := by
  let e := adeleMonoidalReconstruction a b
  obtain ⟨⟨k, p⟩, hk⟩ := e.symm.surjective ⟨η, hη⟩
  have he : η = shiftIso (adeleScalars F L) k p := congrArg Subtype.val hk.symm
  refine ⟨k, ⟨p, he⟩, ?_⟩
  rintro l ⟨q, hl⟩
  exact shift_injective (hl.symm.trans he)

end ArithmeticTensor.FunctionAdeles
