module

public import ArithmeticTensor.Idele
public import ArithmeticTensor.TropicalTopology
public import ArithmeticTensor.ContinuousScalars
public import ArithmeticTensor.MonoidalFiber

/-!
# Tensor reconstruction on the full adèle action groupoid

The theorem of page 3 for number fields. The scalar sheaf consists of
continuous max-plus functions. The objects range over all equivariant
semimodule sheaves. The origin and noninvertible adèles are included.
-/

@[expose] public section

open NumberField CategoryTheory
open scoped NumberField.AdeleRing
noncomputable section

namespace ArithmeticTensor

open ESheaf

variable (K : Type*) [Field K] [NumberField K]

/-- Continuous tropical scalar germs on the entire adèle ring. -/
abbrev adeleScalars := ContinuousScalars.base TropicalReal Kˣ 𝔸[K]

/-- The category C_K in the manuscript. -/
abbrev AdeleSheaf := ESheaf (adeleScalars K)

variable {K}

/-- Evaluation after scalar extension at an adèle. -/
abbrev adeleFiber (a : 𝔸[K]) := omega (adeleScalars K) a

/-- The full reconstruction bijection, oriented from tensor isomorphisms
to the field multipliers which carry a to b. -/
def adeleReconstruction (a b : 𝔸[K]) :
    TensorIso (adeleScalars K) a b ≃ {k : Kˣ // k • a = b} :=
  letI : T2Space 𝔸[K] := adeleHausdorff K
  (reconstruction (adeleScalars K) MaxTropical.add_self a b).symm

/-- The isomorphism acts on every fiber by the recovered multiplier. -/
theorem adeleReconstruction_apply {a b : 𝔸[K]} (η : TensorIso (adeleScalars K) a b)
    (E : AdeleSheaf K) (v : E.fiber a) :
    component η.val.hom E v =
      E.transport (adeleReconstruction a b η).val (adeleReconstruction a b η).property v := by
  have h := (adeleReconstruction a b).symm_apply_apply η
  exact congrArg (fun t : TensorIso (adeleScalars K) a b => component t.val.hom E v) h.symm

/-- The equivalence uses composition of actual natural isomorphisms. -/
def adeleFiberGroupoidEquivalence (K : Type*) [Field K] [NumberField K] :
    AdeleGroupoid K ≌ FiberPoint (adeleScalars K) :=
  letI : T2Space 𝔸[K] := adeleHausdorff K
  reconstructionEquivalence (adeleScalars K) MaxTropical.add_self

/-- At zero every field multiplier defines a distinct tensor automorphism. -/
def adeleAutZero (K : Type*) [Field K] [NumberField K] :
    TensorIso (adeleScalars K) 0 0 ≃ Kˣ :=
  (adeleReconstruction 0 0).trans
    { toFun := Subtype.val
      invFun := fun k => ⟨k, smul_zero k⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- All nonzero adèles have trivial tensor isotropy, even if some local
components vanish. -/
theorem adeleAutSubsingleton {a : 𝔸[K]} (ha : a ≠ 0) :
    Subsingleton (TensorIso (adeleScalars K) a a) := by
  have h (k : {k : Kˣ // k • a = a}) : k.val = 1 := by
    have hm : k.val ∈ MulAction.stabilizer Kˣ a := k.property
    rwa [adele_stabilizer_of_ne_zero ha, Subgroup.mem_bot] at hm
  constructor
  intro f g
  apply (adeleReconstruction a a).injective
  exact Subtype.ext ((h _).trans (h _).symm)

/-- The page 3 bijection stated solely with ordinary natural isomorphisms
and Mathlib's monoidal naturality predicate. -/
def adeleMonoidalReconstruction {L : Type} [Field L] [NumberField L] (a b : 𝔸[L]) :
    {η : adeleFiber a ≅ adeleFiber b // η.hom.IsMonoidal} ≃ {k : Lˣ // k • a = b} :=
  letI : T2Space 𝔸[L] := adeleHausdorff L
  monoidalReconstruction (adeleScalars L) MaxTropical.add_self a b

end ArithmeticTensor
