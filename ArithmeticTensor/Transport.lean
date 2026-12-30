module

public import ArithmeticTensor.Regular
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.Topology.Separation.Basic
public import Mathlib.CategoryTheory.Action

/-!
# Recovering an arrow from the regular object and the open sets

Page 3, steps 1 and 2. We work directly with the prescribed fibers of the
objects P_U. The passage from equivariant sheaves to these fibers and the
extension to all germs are separate questions.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace ArithmeticTensor

variable {R G X : Type*} [CommSemiring R] [Group G] [MulAction G X]

/-- The submodule corresponding to the translates of U which contain x. -/
def translatedFiber (R G : Type*) [CommSemiring R] [Group G] [MulAction G X]
    (x : X) (U : Set X) : Submodule R (G →₀ R) :=
  Finsupp.supported R R {g : G | g⁻¹ • x ∈ U}

/-- The inclusion of this submodule into the regular object realizes the
fiber as free on the labels g with x in gU. -/
def translatedFiberEquiv (R G : Type*) [CommSemiring R] [Group G] [MulAction G X]
    (x : X) (U : Set X) :
    translatedFiber R G x U ≃ₗ[R] ({g : G // g⁻¹ • x ∈ U} →₀ R) :=
  Finsupp.supportedEquivFinsupp {g : G | g⁻¹ • x ∈ U}

@[simp]
theorem basis_mem_translatedFiber [Nontrivial R] (x : X) (U : Set X) (g : G) :
    Finsupp.single g (1 : R) ∈ translatedFiber R G x U ↔ g⁻¹ • x ∈ U := by
  rw [translatedFiber, Finsupp.supported_eq_span_single, Finsupp.single_mem_span_single]
  rfl

theorem leftShift_mem_translatedFiber (x : X) (U : Set X) (k : G) (v : G →₀ R) :
    leftShift R k v ∈ translatedFiber R G (k • x) U ↔ v ∈ translatedFiber R G x U := by
  simp only [translatedFiber, Finsupp.mem_supported', Set.mem_ofPred_eq]
  constructor
  · intro h g hg
    simpa using h (k * g) (by simpa [mul_smul] using hg)
  · intro h t ht
    obtain ⟨g, rfl⟩ := (Equiv.mulLeft k).surjective t
    simpa using h g (by simpa [mul_smul] using ht)

variable [TopologicalSpace X]

/-- Conditions on the regular component supplied by right translations and
by preservation of the subspaces for every open U in both directions. -/
structure IsTransport (x y : X) (F : (G →₀ R) →ₗc[R] (G →₀ R)) : Prop where
  right : CommutesWithRight F
  opens : ∀ U : Set X, IsOpen U → ∀ v : G →₀ R,
    v ∈ translatedFiber R G x U ↔ F v ∈ translatedFiber R G y U

theorem leftShift_isTransport (R : Type*) [CommSemiring R] (x : X) (k : G) :
    IsTransport x (k • x) (leftShift R k) :=
  ⟨leftShift_commutes R k, fun U _ v => (leftShift_mem_translatedFiber x U k v).symm⟩

variable [T0Space X] [Nontrivial R] [NoZeroDivisors R]

/-- The open sets distinguish the source from every other possible preimage. -/
theorem IsTransport.smul_eq {x y : X} {F : (G →₀ R) →ₗc[R] (G →₀ R)}
    (h : IsTransport x y F) : labels F 1 • x = y := by
  apply (smul_eq_iff_eq_inv_smul _).mpr
  apply Inseparable.eq
  rw [inseparable_iff_forall_isOpen]
  intro U hU
  simpa only [map_basis, basis_mem_translatedFiber, inv_one, one_smul] using
    h.opens U hU (Finsupp.single 1 1)

/-- An arrow in the action groupoid is equivalent to a coalgebra map on the
regular object satisfying the right translation and open subspace tests. -/
def regularTransportEquiv (R G : Type*) [CommSemiring R] [Nontrivial R] [NoZeroDivisors R]
    [Group G] [MulAction G X] (x y : X) :
    (ActionCategory.objEquiv G X x ⟶ ActionCategory.objEquiv G X y) ≃
      {F : (G →₀ R) →ₗc[R] (G →₀ R) // IsTransport x y F} where
  toFun f := ⟨leftShift R f.hom, by
    have hf : f.hom • x = y := f.map_val
    have h := leftShift_isTransport R x f.hom
    rw [hf] at h
    exact h⟩
  invFun F := Functor.Elements.homMk (labels F.val 1) F.property.smul_eq
  left_inv f := by
    apply Functor.Elements.hom_ext
    change labels (leftShift R f.hom) 1 = f.hom
    simp [leftShift]
  right_inv F := Subtype.ext F.property.right.eq_leftShift.symm

theorem regularTransportEquiv_apply (x y : X)
    (f : ActionCategory.objEquiv G X x ⟶ ActionCategory.objEquiv G X y) :
    (regularTransportEquiv R G x y f).val = leftShift R f.hom := rfl

@[simp]
theorem regularTransportEquiv_id (R G : Type*) [CommSemiring R] [Nontrivial R]
    [NoZeroDivisors R] [Group G] [MulAction G X] (x : X) :
    (regularTransportEquiv R G x x (𝟙 _)).val = CoalgHom.id R _ :=
  leftShift_one R G

theorem regularTransportEquiv_comp {x y z : X}
    (f : ActionCategory.objEquiv G X x ⟶ ActionCategory.objEquiv G X y)
    (g : ActionCategory.objEquiv G X y ⟶ ActionCategory.objEquiv G X z) :
    (regularTransportEquiv R G x z (f ≫ g)).val =
      (regularTransportEquiv R G y z g).val.comp (regularTransportEquiv R G x y f).val :=
  leftShift_mul R g.hom f.hom

end ArithmeticTensor
