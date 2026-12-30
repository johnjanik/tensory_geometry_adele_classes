module

public import ArithmeticTensor.TensorStructure

/-! # Symmetric monoidal structure, with coherence checked on stalks -/

@[expose] public section

open Filter Topology CategoryTheory
open scoped TensorProduct
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}
variable {E F H : ESheaf B} {x y z : X}

/-- The underlying semimodule at a point before evaluation of scalars. -/
abbrev stalk (E : ESheaf B) (x : X) := SemimoduleCat.of (B.O x) (E.M x)

abbrev stalkMap (f : E ⟶ F) (x : X) : E.stalk x ⟶ F.stalk x :=
  SemimoduleCat.ofHom (f.app x)

theorem stalk_ext {f h : E ⟶ F} (he : ∀ x, stalkMap f x = stalkMap h x) : f = h := by
  apply Hom.ext
  funext x
  exact congrArg SemimoduleCat.Hom.hom (he x)

variable [ContinuousConstSMul G X]

instance : MonoidalCategoryStruct (ESheaf B) where
  tensorObj := tensor
  tensorHom := tensorMap
  whiskerLeft E _ _ f := tensorMap (𝟙 E) f
  whiskerRight f E := tensorMap f (𝟙 E)
  tensorUnit := unit B
  associator := reassoc
  leftUnitor := leftUnit
  rightUnitor := rightUnit

open SemimoduleCat.MonoidalCategory

instance : MonoidalCategory (ESheaf B) := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun E F => stalk_ext fun x =>
    id_tensorHom_id (E.stalk x) (F.stalk x))
  (tensorHom_comp_tensorHom := fun f g h k => stalk_ext fun x =>
    tensorHom_comp_tensorHom (stalkMap f x) (stalkMap g x) (stalkMap h x) (stalkMap k x))
  (associator_naturality := fun f g h => stalk_ext fun x =>
    associator_naturality (stalkMap f x) (stalkMap g x) (stalkMap h x))
  (leftUnitor_naturality := fun f => stalk_ext fun x => leftUnitor_naturality (stalkMap f x))
  (rightUnitor_naturality := fun f => stalk_ext fun x => rightUnitor_naturality (stalkMap f x))
  (pentagon := fun D E F H => stalk_ext fun x =>
    pentagon (D.stalk x) (E.stalk x) (F.stalk x) (H.stalk x))
  (triangle := fun E F => stalk_ext fun x => triangle (E.stalk x) (F.stalk x))

instance : SymmetricCategory (ESheaf B) where
  braiding := swap
  braiding_naturality_left f E := stalk_ext fun x =>
    braiding_naturality_left (stalkMap f x) (E.stalk x)
  braiding_naturality_right E _ _ f := stalk_ext fun x =>
    braiding_naturality_right (E.stalk x) (stalkMap f x)
  hexagon_forward E F H := stalk_ext fun x =>
    hexagon_forward (E.stalk x) (F.stalk x) (H.stalk x)
  hexagon_reverse E F H := stalk_ext fun x =>
    hexagon_reverse (E.stalk x) (F.stalk x) (H.stalk x)
  symmetry E F := stalk_ext fun x => SymmetricCategory.symmetry (E.stalk x) (F.stalk x)

end ArithmeticTensor.ESheaf
