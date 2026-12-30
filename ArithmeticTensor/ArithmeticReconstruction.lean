module

public import ArithmeticTensor.ArithmeticValued

/-!
# The Arithmetic Site tensor automorphism groups (page 5)

Transport the ordered-group stabilizer computation across the equivalence
of groupoids. The automorphisms here act on the entire evaluated fiber
functor on internal semimodules.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ArithmeticSite

open MaxTropical Opposite
open scoped ArithmeticTensor

namespace Valued

variable (x y : Valued)

/-- On generators of every semimodule fiber, transport is given by the
corresponding map on the underlying sheaf of sets. -/
theorem reconstruction_germ (f : x.Arrow y) (M : Topos.SMod scalars)
    (t : x.point.inv.obj M.obj) :
    Topos.Point.component ((x.reconstruction y).symm f).val.hom M (x.point.germ M t) =
      y.point.germ M ((inverseImageIso x.H y.H f.val).hom.app M.obj t) :=
  Topos.Point.reconstruction_symm_germ add_self ((x.arrowEquiv y) f) M t

/-- Restricting a character equation to the finite scalars loses no information. -/
theorem mem_stabilizer_iff (e : x.H.carrier ≃+o x.H.carrier) :
    e.toAddEquiv ∈ RankOne.stabilizer x.χ ↔
      ∀ a, x.χ ((RankGroup.ofOrderIso e).hom.onMax a) = x.χ a := by
  rw [RankOne.mem_stabilizer]
  constructor
  · rintro ⟨-, h⟩ a
    rcases maxCases a with rfl | ⟨k, rfl⟩
    · rw [map_zero]
    · exact h k
  · exact fun h => ⟨e.strictMono, fun k => h (RankOne.finite k)⟩

def toArrow (a : Multiplicative (RankOne.stabilizer x.χ)) : x.Arrow x := by
  let e : x.H.carrier ≃+o x.H.carrier :=
    ⟨a.toAdd.val, fun {_ _} => a.toAdd.property.1.le_iff_le⟩
  exact ⟨e, (x.mem_stabilizer_iff e).mp a.toAdd.property⟩

/-- Automorphisms of the pair (H, χ) are the ordered character stabilizer. -/
def stabilizerEquiv : Aut x ≃* Multiplicative (RankOne.stabilizer x.χ) where
  toFun a := Multiplicative.ofAdd ⟨a.asIso.hom.val.toAddEquiv,
    (x.mem_stabilizer_iff _).mpr a.asIso.hom.property⟩
  invFun a := .of ((Groupoid.isoEquivHom x x).symm (x.toArrow a))
  left_inv _ := Aut.ext (Iso.ext (Subtype.ext (OrderAddMonoidIso.ext (fun _ => rfl))))
  right_inv _ := Multiplicative.toAdd.injective (Subtype.ext (AddEquiv.ext (fun _ => rfl)))
  map_mul' _ _ := Multiplicative.toAdd.injective (Subtype.ext (AddEquiv.ext (fun _ => rfl)))

abbrev fiber : Topos.Point.FiberPoint scalars TropicalReal := ⟨x.point⟩

/-- The group structure is composition of tensor natural isomorphisms. -/
def tensorAut : Aut x.fiber ≃* Multiplicative (RankOne.stabilizer x.χ) :=
  (fiberEquivalence.fullyFaithfulFunctor.autMulEquivOfFullyFaithful x).symm.trans
    x.stabilizerEquiv

theorem tensorAut_subsingleton (h : Function.Injective (RankOne.restriction x.χ)) :
    Subsingleton (Aut x.fiber) := by
  let _ := RankOne.stabilizer_subsingleton x.χ h
  exact x.tensorAut.injective.subsingleton

/-- The full positive rational multiplier group occurs at a character
which sends finite scalars to the tropical unit. -/
def tensorAut_scales (h : RankOne.restriction x.χ = 0) :
    Aut x.fiber ≃* RankOne.scales x.H.carrier :=
  x.tensorAut.trans (RankOne.booleanStabilizer x.χ h).symm

theorem tensorAut_cases :
    (Function.Injective (RankOne.restriction x.χ) ∧ Subsingleton (Aut x.fiber)) ∨
    (RankOne.restriction x.χ = 0 ∧ Nonempty (Aut x.fiber ≃* RankOne.scales x.H.carrier)) := by
  rcases RankOne.dichotomy x.χ with hi | hz
  · exact Or.inl ⟨hi, x.tensorAut_subsingleton hi⟩
  · exact Or.inr ⟨hz, ⟨x.tensorAut_scales hz⟩⟩

def boolean (H : RankGroup) : Valued := ⟨H, RankOne.boolean H.carrier⟩

def inclusion (H : RankGroup) : Valued := ⟨H, RankOne.inclusion H.carrier⟩

def booleanTensorAut (H : RankGroup) :
    Aut (boolean H).fiber ≃* RankOne.scales H.carrier :=
  (boolean H).tensorAut.trans (RankOne.booleanScales H.carrier).symm

theorem inclusionTensorAut (H : RankGroup) : Subsingleton (Aut (inclusion H).fiber) := by
  let _ : Subsingleton (RankOne.stabilizer (inclusion H).χ) :=
    RankOne.inclusion_subsingleton H.carrier
  exact (inclusion H).tensorAut.injective.subsingleton

end Valued
end ArithmeticTensor.ArithmeticSite
