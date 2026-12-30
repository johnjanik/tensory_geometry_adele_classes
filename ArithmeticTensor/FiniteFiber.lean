module

public import ArithmeticTensor.FiniteMonoidal
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The fixed-scalar fiber functor and its tensor automorphisms

The target is the based finite free category, presented as representations
of the trivial group. Its morphisms are precisely all tropical matrices.
We use Mathlib monoidal natural isomorphisms, with composition as group law.
-/

@[expose] public section

open CategoryTheory Matrix Equiv
open scoped ArithmeticTensor Kronecker MonoidalCategory
noncomputable section

namespace ArithmeticTensor.FiniteFree

def monoidalAut {C B : Type 1} [Category.{0} C] [Category.{0} B]
    [MonoidalCategory C] [MonoidalCategory B] (F : C ⥤ B) [F.Monoidal] :
    Subgroup (Aut F) where
  carrier := {u | u.asIso.hom.IsMonoidal}
  one_mem' := by change NatTrans.IsMonoidal (𝟙 F); infer_instance
  mul_mem' {u v} hu hv := by
    have : u.asIso.hom.IsMonoidal := hu
    have : v.asIso.hom.IsMonoidal := hv
    change NatTrans.IsMonoidal (v.asIso.hom ≫ u.asIso.hom)
    infer_instance
  inv_mem' {u} hu := by
    have : u.asIso.hom.IsMonoidal := hu
    change u.asIso.inv.IsMonoidal
    infer_instance

namespace Split
variable {R S : Type} [CommSemiring R] [CommSemiring S] {σ : ℕ+ → R →+* R}
    (d : Split R S σ) (r : S →+* TropicalReal)

abbrev Vect := Rep Unit TropicalReal

def omega : System ℕ+ R σ ⥤ Vect :=
  System.change (1 : Unit →* ℕ+) (r.comp d.red) (fun _ x => congrArg r (d.reduce 1 x))

instance : (d.omega r).Braided := by unfold omega; infer_instance

abbrev TensorAut := ↥(monoidalAut (d.omega r))

variable {X Y Z : System ℕ+ R σ}

def evalMat (f : X ⟶ Y) : Matrix Y.I X.I TropicalReal := f.mat.map (r.comp d.red)

theorem eval_id (X : System ℕ+ R σ) : d.evalMat r (𝟙 X) = 1 := System.map_one_mat _

theorem eval_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    d.evalMat r (f ≫ g) = d.evalMat r g * d.evalMat r f := Matrix.map_mul

theorem eval_inv (e : X ≅ Y) : d.evalMat r e.inv * d.evalMat r e.hom = 1 := by
  rw [← eval_comp, e.hom_inv_id, eval_id]

theorem inv_eval (e : X ≅ Y) : d.evalMat r e.hom * d.evalMat r e.inv = 1 := by
  rw [← eval_comp, e.inv_hom_id, eval_id]

/-- The component of an actual natural isomorphism, as a matrix unit. -/
def component (a : d.TensorAut r) (X : System ℕ+ R σ) : (Matrix X.I X.I TropicalReal)ˣ where
  val := (a.val.asIso.hom.app X).mat
  inv := (a.val.asIso.inv.app X).mat
  val_inv := congrArg System.Hom.mat (a.val.asIso.inv_hom_id_app X)
  inv_val := congrArg System.Hom.mat (a.val.asIso.hom_inv_id_app X)

theorem component_mul (a b : d.TensorAut r) (X : System ℕ+ R σ) :
    d.component r (a*b) X = d.component r a X * d.component r b X := Units.ext rfl

theorem natural (a : d.TensorAut r) (f : X ⟶ Y) :
    (d.component r a Y).val * d.evalMat r f = d.evalMat r f * (d.component r a X).val :=
  congrArg System.Hom.mat (a.val.asIso.hom.naturality f)

theorem tensor_component (a : d.TensorAut r) (X Y : System ℕ+ R σ) :
    (d.component r a (System.tensor X Y)).val =
      (d.component r a X).val ⊗ₖ (d.component r a Y).val := by
  have ha : a.val.asIso.hom.IsMonoidal := a.property
  have e := congrArg System.Hom.mat (ha.tensor X Y)
  change (d.component r a (System.tensor X Y)).val * 1 =
    1 * ((d.component r a X).val ⊗ₖ (d.component r a Y).val) at e
  rw [Matrix.mul_one] at e
  exact e.trans (Matrix.one_mul ((d.component r a X).val ⊗ₖ (d.component r a Y).val))

theorem component_ext {a b : d.TensorAut r}
    (h : ∀ X, d.component r a X = d.component r b X) : a = b :=
  Subtype.ext (Aut.ext (Iso.ext (NatTrans.ext (funext fun X =>
    System.Hom.ext (congrArg Units.val (h X))))))

theorem vect_comm {U V : Vect} (B : Matrix V.I U.I TropicalReal) (n : Unit) :
    B * U.A n = V.A n * B.map (RingHom.id TropicalReal) := by
  have hn : n = 1 := Subsingleton.elim _ _
  rw [hn, U.one, V.one, Matrix.mul_one, Matrix.one_mul]
  rfl

def matrixIso {U : Vect} (B : (Matrix U.I U.I TropicalReal)ˣ) : U ≅ U :=
  System.isoOfInv ⟨B.val,vect_comm B.val⟩ B.inv B.inv_val B.val_inv

/-- The converse matrix criterion for monoidal natural isomorphisms. -/
def assemble (A : ∀ X : System ℕ+ R σ, (Matrix X.I X.I TropicalReal)ˣ)
    (nat : ∀ {X Y} (f : X ⟶ Y), (A Y).val * d.evalMat r f = d.evalMat r f * (A X).val)
    (unit : (A (System.trivial σ)).val = 1)
    (tensor : ∀ X Y, (A (System.tensor X Y)).val = (A X).val ⊗ₖ (A Y).val) :
    d.TensorAut r := by
  let e : d.omega r ≅ d.omega r :=
    NatIso.ofComponents (fun X => matrixIso (U := (d.omega r).obj X) (A X))
      (fun f => System.Hom.ext (nat f))
  refine ⟨Aut.of e, show e.hom.IsMonoidal from ?_⟩
  constructor
  · apply System.Hom.ext
    change (A (System.trivial σ)).val * 1 = 1
    rw [mul_one, unit]
  · intro X Y
    apply System.Hom.ext
    change (A (System.tensor X Y)).val * 1 = 1 * ((A X).val ⊗ₖ (A Y).val)
    rw [Matrix.mul_one]
    exact (tensor X Y).trans (Matrix.one_mul ((A X).val ⊗ₖ (A Y).val)).symm

end Split
end ArithmeticTensor.FiniteFree
