module

public import ArithmeticTensor.WeightedMaps
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-! # The profinite action on finite sets and its regular quotients -/

@[expose] public section

open CategoryTheory Equiv ProfiniteGrp
noncomputable section

namespace ArithmeticTensor.FiniteFree

abbrev Index := FiniteIndexNormalSubgroup D
abbrev Q (N : Index) := D ⧸ N.toSubgroup
abbrev Hat := ↥(ProfiniteCompletion.completion (GrpCat.of D))

namespace Hat

def pr (N : Index) : Hat →* Q N where
  toFun z := z.val N
  map_one' := rfl
  map_mul' _ _ := rfl

def mk (x : ∀ N : Index, Q N) (h : ∀ N M : Index, ∀ f : N ≤ M,
    QuotientGroup.map _ _ (MonoidHom.id D) f (x N) = x M) :
    Hat := ⟨x, fun N M f => h N M f.le⟩

theorem ext {z y : Hat} (h : ∀ N, pr N z = pr N y) : z = y := Subtype.ext (funext h)

def kernel {I : Type} [Fintype I] (p : D →* Perm I) : Index := by
  classical
  exact { toSubgroup := p.ker }

def onQuotient {I : Type} [Fintype I] (p : D →* Perm I) : Q (kernel p) →* Perm I :=
  QuotientGroup.lift _ p le_rfl

def action {I : Type} [Fintype I] (p : D →* Perm I) : Hat →* Perm I :=
  (onQuotient p).comp (pr (kernel p))

theorem lower (z : Hat) {N M : Index} (h : N ≤ M)
    {d : D} (hd : QuotientGroup.mk' N.toSubgroup d = pr N z) :
    QuotientGroup.mk' M.toSubgroup d = pr M z := by
  let f := QuotientGroup.map N.toSubgroup M.toSubgroup (MonoidHom.id D) h
  have e : f (pr N z) = pr M z := z.property h.hom
  rw [← e, ← hd]
  rfl

theorem simultaneous (z : Hat) (N M L : Index) :
    ∃ d : D, QuotientGroup.mk' N.toSubgroup d = pr N z ∧
      QuotientGroup.mk' M.toSubgroup d = pr M z ∧ QuotientGroup.mk' L.toSubgroup d = pr L z := by
  let K : Index := N ⊓ M ⊓ L
  obtain ⟨d,h⟩ := QuotientGroup.mk'_surjective K.toSubgroup (pr K z)
  exact ⟨d, lower z (le_trans inf_le_left inf_le_left) h,
    lower z (le_trans inf_le_left inf_le_right) h, lower z inf_le_right h⟩

theorem action_eq {I : Type} [Fintype I] (p : D →* Perm I) (z : Hat) {d : D}
    (h : QuotientGroup.mk' (kernel p).toSubgroup d = pr (kernel p) z) :
    action p z = p d :=
  congrArg (onQuotient p) h.symm

theorem representative {I : Type} [Fintype I] (p : D →* Perm I) (z : Hat) :
    ∃ d, action p z = p d := by
  obtain ⟨d,h⟩ := QuotientGroup.mk'_surjective (kernel p).toSubgroup (pr (kernel p) z)
  exact ⟨d, action_eq _ _ h⟩

end Hat

namespace Weighted
variable {G : Type} [AddCommGroup G]

/-- The regular permutation object, with zero character on every basis vector. -/
abbrev regular (G : Type) [AddCommGroup G] (N : Index) : Weighted G where
  I := Q N
  fin := Subgroup.fintypeQuotientOfFiniteIndex
  dec := Classical.typeDecidableEq _
  p := (MulAction.toPermHom (Q N) (Q N)).comp (QuotientGroup.mk' N.toSubgroup)
  w _ := 0
  inv _ _ := rfl

theorem regular_act (N : Index) (d : D) (i : Q N) :
    (regular G N).p d i = QuotientGroup.mk' N.toSubgroup d * i := rfl

theorem regular_hat (N : Index) (z : Hat) (i : Q N) :
    @Hat.action _ (regular G N).fin (regular G N).p z i = Hat.pr N z * i := by
  let := (regular G N).fin
  obtain ⟨d,h,k,_⟩ := Hat.simultaneous z (Hat.kernel (regular G N).p) N N
  rw [Hat.action_eq _ _ h, regular_act, k]

theorem inv_hat (C : Weighted G) (z : Hat) (i : C.I) :
    C.w ((Hat.action C.p z)⁻¹ i) = C.w i := by
  obtain ⟨d,h⟩ := Hat.representative C.p z
  rw [h, C.inv]

theorem tensor_hat (C E : Weighted G) (z : Hat) :
    Hat.action (C.tensor E).p z = (Hat.action C.p z).prodCongr (Hat.action E.p z) := by
  obtain ⟨d,h,k,l⟩ :=
    Hat.simultaneous z (Hat.kernel (C.tensor E).p) (Hat.kernel C.p) (Hat.kernel E.p)
  rw [Hat.action_eq _ _ h, Hat.action_eq _ _ k, Hat.action_eq _ _ l]
  rfl

end Weighted
end ArithmeticTensor.FiniteFree
