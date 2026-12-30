module

public import ArithmeticTensor.AdeleDoubleQuotient
public import ArithmeticTensor.ArithmeticWeights
public import Mathlib.CategoryTheory.Skeletal

/-!
# Tropical points of the Arithmetic Site and the rational adèle double quotient

To a representative a attach H(a_f) and the character q ↦ |a∞| q on
finite elements of its tropical stalk. The criterion for two such points
to be isomorphic is exactly equality of their double classes. The target
uses all geometric points with tropical character, via the reconstruction
and classification results of pages 4–5.
-/

@[expose] public section

open CategoryTheory NumberField
open scoped ArithmeticTensor NumberField.AdeleRing
noncomputable section

namespace ArithmeticTensor.RationalAdele

open ArithmeticSite

def valued (a : 𝔸[ℚ]) : Valued :=
  Valued.weighted (rank a.2) |arch a| (abs_nonneg _)

theorem valued_restriction (a : 𝔸[ℚ]) (q : (valued a).H.carrier) :
    RankOne.restriction (valued a).χ q = |arch a| * ((q : ℚ) : ℝ) :=
  DFunLike.congr_fun (Valued.weighted_restriction (rank a.2) _ (abs_nonneg _)) q

theorem valued_assemble (t : ℝ) (ht : 0 ≤ t) (a : FinitePart) :
    valued (assemble t a) = Valued.weighted (rank a) t ht := by
  simp only [valued, arch_assemble, abs_of_nonneg ht]
  rfl

theorem valued_surjective : Function.Surjective valued := by
  intro x
  obtain ⟨t, ht, hx⟩ := x.exists_weighted
  obtain ⟨a, ha⟩ := rank_surjective x.H
  exact ⟨assemble t a, (valued_assemble t ht a).trans
    ((congrArg (fun H => Valued.weighted H t ht) ha).trans hx.symm)⟩

theorem valued_iso_iff (a b : 𝔸[ℚ]) :
    Nonempty (valued a ≅ valued b) ↔ doubleClass a = doubleClass b := by
  rw [← toSkeleton_eq_toSkeleton_iff, eq_comm, toSkeleton_eq_toSkeleton_iff, criterion]
  exact (Groupoid.isoEquivHom _ _).nonempty_congr.trans
    (Valued.weighted_arrow_iff (rank b.2) (rank a.2) _ _ (abs_nonneg _) (abs_nonneg _))

/-- Descent of the map on representatives to isomorphism classes. -/
def valuedClass : DoubleQuotient → Skeleton Valued :=
  Quotient.lift (fun a => toSkeleton (valued a)) fun a b h =>
    toSkeleton_eq_toSkeleton_iff.mpr ((valued_iso_iff a b).mpr (Quotient.sound h))

theorem valuedClass_injective : Function.Injective valuedClass := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b => exact fun e => (valued_iso_iff a b).mp (toSkeleton_eq_toSkeleton_iff.mp e)

theorem valuedClass_surjective : Function.Surjective valuedClass := by
  intro y
  obtain ⟨a, ha⟩ := valued_surjective ((fromSkeleton Valued).obj y)
  exact ⟨doubleClass a, (congrArg toSkeleton ha).trans (toSkeleton_fromSkeleton_obj y)⟩

def valuedEquiv : DoubleQuotient ≃ Skeleton Valued :=
  Equiv.ofBijective valuedClass ⟨valuedClass_injective, valuedClass_surjective⟩

abbrev ArithmeticPoint := Topos.Point scalars TropicalReal

def arithmeticPoint (a : 𝔸[ℚ]) : ArithmeticPoint := (valued a).point

/-- Isomorphism classes of all tropical points of the Arithmetic Site (page 1). -/
def arithmeticEquiv : DoubleQuotient ≃ Skeleton ArithmeticPoint :=
  valuedEquiv.trans Valued.classification.skeletonIsoCat.objEquiv

theorem arithmeticEquiv_apply (a : 𝔸[ℚ]) :
    arithmeticEquiv (doubleClass a) = toSkeleton (arithmeticPoint a) := by
  exact congr_toSkeleton_of_iso (Valued.realize.mapIso (fromSkeletonToSkeletonIso (valued a)))

theorem arithmetic_iso_iff (a b : 𝔸[ℚ]) :
    Nonempty (arithmeticPoint a ≅ arithmeticPoint b) ↔ doubleClass a = doubleClass b := by
  rw [← toSkeleton_eq_toSkeleton_iff, ← arithmeticEquiv_apply, ← arithmeticEquiv_apply,
    arithmeticEquiv.injective.eq_iff]

/-- The same quotient classifies the full semimodule fiber functors up to tensor isomorphism. -/
theorem arithmetic_tensorIso_iff (a b : 𝔸[ℚ]) :
    Nonempty ((arithmeticPoint a).TensorIso (arithmeticPoint b)) ↔
      doubleClass a = doubleClass b :=
  ((valued a).reconstruction (valued b)).nonempty_congr.trans
    ((Groupoid.isoEquivHom _ _).symm.nonempty_congr.trans (valued_iso_iff a b))

end ArithmeticTensor.RationalAdele
