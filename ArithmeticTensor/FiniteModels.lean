module

public import ArithmeticTensor.FiniteFiber
public import ArithmeticTensor.WeightedSymmetry

/-!
# Character-weighted models inside the two finite free categories

Every object admits a presentation by a weighted finite set. We keep
the original morphisms and prove the matrix test for all of them.
-/

@[expose] public section

open CategoryTheory Matrix Equiv
open scoped ArithmeticTensor Kronecker
noncomputable section

namespace ArithmeticTensor.FiniteFree

namespace System

variable {S : Type} [CommSemiring S]

instance restrict_equivalence : (restrict (S := S)).IsEquivalence where
  faithful := ⟨fun {X Y _ _} h => Hom.ext
    (congrArg (fun f : restrict.obj X ⟶ restrict.obj Y => f.mat) h)⟩
  full := ⟨fun {X Y} f => by
    have c (d) := rational_comm f d
    simp only [extend_restrict] at c
    exact ⟨⟨f.mat, c⟩, rfl⟩⟩
  essSurj := ⟨fun X => ⟨X.extended, ⟨reindex (Equiv.refl X.I)
    fun n i j => congrFun₂ (X.rational_incl n) i j⟩⟩⟩

end System

namespace Split

variable {R G : Type} [CommSemiring R] [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {σ : ℕ+ → R →+* R} (d : Split R (MaxPlus G) σ) (r : MaxPlus G →+* TropicalReal)

abbrev realize : Rep D (MaxPlus G) ⥤ System ℕ+ R σ := System.restrict ⋙ d.constants

abbrev model (C : Weighted G) : System ℕ+ R σ where
  I := C.I
  A n := (C.matrix (incl n)).map d.lift
  unit := (d.realize.obj C.rep).unit
  one := (d.realize.obj C.rep).one
  mul := (d.realize.obj C.rep).mul

theorem eval_realize {C E : Weighted G} (f : C.rep ⟶ E.rep) :
    d.evalMat r (d.realize.map f) = f.mat.map r :=
  Matrix.ext fun _ _ => congrArg r (d.retract _)

def modelTensor (C E : Weighted G) :
    d.model (C.tensor E) ≅ System.tensor (d.model C) (d.model E) :=
  System.reindex (Equiv.refl (C.I × E.I)) fun n i j => by
    have h := congrArg (fun A => A.map d.lift) (C.tensor_act E (incl n))
    rw [System.map_kron] at h
    exact congrFun₂ h i j

def modelUnit :
    d.model (Weighted.line (0 : W G)) ≅ System.trivial σ :=
  System.reindex (Equiv.refl Unit) fun n i j => by
    have e : (Weighted.line (0 : W G)).matrix (incl n) = 1 := by
      exact mono_id
    exact congrFun₂ ((congrArg (fun A => A.map d.lift) e).trans
      (System.map_one_mat d.lift)) i j

theorem eval_modelTensor (C E : Weighted G) :
    d.evalMat r (d.modelTensor C E).hom = (1 : Matrix (C.I × E.I) _ TropicalReal) :=
  System.map_one_mat (r.comp d.red)

theorem eval_modelUnit : d.evalMat r d.modelUnit.hom = (1 : Matrix Unit Unit TropicalReal) :=
  System.map_one_mat (r.comp d.red)

def restrictAut (a : d.TensorAut r) : Weighted.Family G where
  app C := d.component r a (d.model C)
  natural {C E} f hp hw := by
    let g : C.rep ⟶ E.rep := ⟨lin f, Weighted.lin_intertwines f hp hw⟩
    have e := d.natural r a (d.realize.map g)
    have h : d.evalMat r (d.realize.map g) = lin (R := TropicalReal) f :=
      (d.eval_realize r g).trans (map_lin f r)
    rw [h] at e
    exact e
  tensor C E := by
    have e := d.natural r a (d.modelTensor C E).hom
    have k : (d.component r a (System.tensor (d.model C) (d.model E))).val =
        (d.component r a (d.model (C.tensor E))).val := by
      have h := d.eval_modelTensor r C E
      rw [h] at e
      exact (Matrix.mul_one _).symm.trans (e.trans (Matrix.one_mul _))
    exact k.symm.trans (d.tensor_component r a _ _)

variable [DivisibleWeights G] [Idempotent R] [Nontrivial R] [NoZeroDivisors R]

theorem presentation (X : System ℕ+ R σ) : ∃ C : Weighted G, Nonempty (d.model C ≅ X) := by
  let Y := d.realize.objPreimage X
  let e := d.realize.objObjPreimageIso X
  exact ⟨Y.normal, ⟨d.realize.mapIso Y.normalIso ≪≫ e⟩⟩

def basisModel (X : System ℕ+ R σ) := (d.presentation X).choose

def present (X : System ℕ+ R σ) : d.model (d.basisModel X) ≅ X :=
  (d.presentation X).choose_spec.some

omit [Idempotent R] [Nontrivial R] [NoZeroDivisors R] in
theorem sym_comm (z : Params G) {C E : Weighted G} (f : d.model C ⟶ d.model E) :
    (E.sym z).val * d.evalMat r f = d.evalMat r f * (C.sym z).val := by
  obtain ⟨g,hg⟩ := d.realize.map_surjective (X := C.rep) (Y := E.rep) f
  have h : Weighted.Intertwines C E g.mat := g.comm
  have eq : d.evalMat r f = g.mat.map r := by
    exact (congrArg (fun h : d.model C ⟶ d.model E => d.evalMat r h) hg.symm).trans
      (d.eval_realize r g)
  rw [eq]
  exact Weighted.sym_natural r z h

end Split
end ArithmeticTensor.FiniteFree
