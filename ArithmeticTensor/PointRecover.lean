module

public import ArithmeticTensor.PointProbe
public import ArithmeticTensor.Rigidity

/-!
# Recovering the underlying geometric point

Evaluate the function tests on the universal function into a free
semimodule. Invertibility and preservation of the unit force its value
to be a single basis vector. Its label is natural on the whole topos.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v

namespace ArithmeticTensor.Topos

variable {C : Type v} [Category.{u} C] [HasFiniteLimits C] {O : Scalars C}
  {R : Type u} [CommSemiring R]

namespace Point

variable {p q s : Point O R} {M N H : SMod O}
  {V : Type u} [AddCommMonoid V] [Module R V]

open Finsupp

variable {X Y : C}

def label (R : Type u) [CommSemiring R] {I : Type u} (i : I) : I →₀ R := single i 1

theorem label_injective (R : Type u) [CommSemiring R] [Nontrivial R] {I : Type u} :
    Function.Injective (label R (I := I)) := single_left_injective one_ne_zero

theorem lift_label {I : Type u} (f : I → V) (i : I) :
    linearCombination R f (label R i) = f i :=
  (linearCombination_single R _ _).trans (one_smul R _)

def freeMap (η : p.omega ⟶ q.omega) (X : C) :
    (p.inv.obj X →₀ R) →ₗ[R] (q.inv.obj X →₀ R) :=
  linearCombination R (probe η X (label R))

theorem freeMap_label (η : p.omega ⟶ q.omega) (t : p.inv.obj X) :
    freeMap η X (label R t) = probe η X (label R) t := lift_label _ _

theorem freeMap_cancel (η : p.omega ≅ q.omega) (X : C) :
    (freeMap η.inv X).comp (freeMap η.hom X) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro i a
  rw [← Finsupp.smul_single_one, map_smul, LinearMap.id_apply]
  apply congrArg (a • ·)
  change freeMap η.inv X (freeMap η.hom X (label R i)) = label R i
  rw [freeMap_label, probe_linear]
  simp only [freeMap_label]
  rw [probe_comp, η.hom_inv_id, probe_id]

def freeEquiv (η : p.omega ≅ q.omega) (X : C) :
    (p.inv.obj X →₀ R) ≃ₗ[R] (q.inv.obj X →₀ R) :=
  LinearEquiv.ofLinearMap (freeMap η.hom X) (freeMap η.inv X)
    (freeMap_cancel η.symm X) (freeMap_cancel η X)

variable [Nontrivial R] [NoZeroDivisors R] {η : p.omega ≅ q.omega}
  (h : Unital η) (idem : ∀ a : R, a + a = a)
include h idem

theorem exists_label (t : p.inv.obj X) :
    ∃ j, probe η.hom X (label R) t = label R j := by
  let ε : (p.inv.obj X →₀ R) →ₗ[R] R := linearCombination R (fun _ => (1 : R))
  have hε (i : p.inv.obj X) : ε (label R i) = 1 := lift_label _ _
  have hμ (j : q.inv.obj X) : ε ((freeEquiv η X).symm (single j 1)) = 1 := by
    change ε (freeMap η.inv X (label R j)) = 1
    rw [freeMap_label, probe_linear]
    simp only [hε]
    exact h.symm.probe_one j
  rw [← freeMap_label]
  exact ESheaf.basis_of_aug idem (freeEquiv η X) ε hε hμ t

def recover (h : Unital η) (idem : ∀ a : R, a + a = a) (X : C) (t : p.inv.obj X) :
    q.inv.obj X :=
  (exists_label h idem t).choose

/-- Every function test is evaluation at the same recovered label. -/
theorem probe_eq (f : q.inv.obj X → V) (t : p.inv.obj X) :
    probe η.hom X f t = f (recover h idem X t) := by
  have he : probe η.hom X (label R) t = label R (recover h idem X t) :=
    (exists_label h idem t).choose_spec
  have hl := congrArg (linearCombination R f) he
  rw [probe_linear, lift_label] at hl
  simpa only [lift_label] using hl

theorem recover_natural (k : X ⟶ Y) (t : p.inv.obj X) :
    recover h idem Y (p.inv.map k t) = q.inv.map k (recover h idem X t) := by
  apply label_injective R
  exact ((probe_eq h idem (label R) (p.inv.map k t)).symm.trans
    (probe_pre η.hom k (label R) t).symm).trans
    (probe_eq h idem (fun a => label R (q.inv.map k a)) t)

theorem recover_inverse (t : p.inv.obj X) :
    recover h.symm idem X (recover h idem X t) = t := by
  apply label_injective R
  rw [← probe_eq h.symm idem (label R), Iso.symm_hom,
    ← probe_eq h idem (probe η.inv X (label R)),
    probe_comp, η.hom_inv_id, probe_id]

def recoverNat (h : Unital η) (idem : ∀ a : R, a + a = a) : p.inv ⟶ q.inv where
  app X := ↾(recover h idem X)
  naturality X Y k := by
    ext t
    exact recover_natural h idem k t

def recoverIso (h : Unital η) (idem : ∀ a : R, a + a = a) : p.inv ≅ q.inv where
  hom := recoverNat h idem
  inv := recoverNat h.symm idem
  hom_inv_id := by ext X t; exact recover_inverse h idem t
  inv_hom_id := by ext X t; exact recover_inverse h.symm idem t

theorem recover_char (a : p.inv.obj O.obj) :
    q.χ (recover h idem O.obj a) = p.χ a :=
  (probe_eq h idem q.χ a).symm.trans (h.probe_char a)

theorem recover_germ (M : SMod O) (t : p.inv.obj M.obj) :
    component η.hom M (p.germ M t) = q.germ M (recover h idem M.obj t) :=
  (probe_germ η.hom (LinearMap.id (M := q.fiber M) (R := R)) t).symm.trans
    (probe_eq h idem (q.germ M) t)

end Point
end ArithmeticTensor.Topos
