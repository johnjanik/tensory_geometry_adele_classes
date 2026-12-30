module

public import ArithmeticTensor.TensorComparison
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-! # Structural maps for the symmetric tensor product of sheaves -/

@[expose] public section

open Filter Topology CategoryTheory
open scoped TensorProduct
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}
variable {E F H : ESheaf B} {x y z : X}
variable [ContinuousConstSMul G X]

/-- To check a map out of a tensor sheaf it suffices to check pure tensors. -/
def tensorOut (f : ∀ x, Tensor.T E F x →ₗ[B.O x] H.M x)
    (hf : ∀ {s t x}, E.charts.good s x → F.charts.good t x →
      H.charts.good (fun y => f y (s y ⊗ₜ[B.O y] t y)) x)
    (he : ∀ g : G, ∀ {x y : X} (p : g • x = y) (m : E.M x) (n : F.M x),
      f y (E.tr g p m ⊗ₜ[B.O y] F.tr g p n) = H.tr g p (f x (m ⊗ₜ[B.O x] n))) :
    Hom (tensor E F) H where
  app := f
  good := by
    intro s x hs
    change Tensor.Good E F s x at hs
    induction hs with
    | zero => simpa using H.zero _
    | pure h k => exact hf h k
    | add _ _ ih it => simpa only [map_add] using H.add ih it
    | congr _ h ih => exact H.charts.congr ih (h.mono fun y hy => congrArg (f y) hy)
  equiv := by
    intro g x y p m
    change Tensor.T E F x at m
    induction m using TensorProduct.inductionOn with
    | tmul m n => exact he g p m n
    | add _ _ ih it => simp only [map_add, ih, it]

/-- A stalkwise inverse preserves sections because every germ extends
and equal sections agree throughout a neighborhood. -/
def isoOfStalks (f : Hom E F) (e : ∀ x, E.M x ≃ₗ[B.O x] F.M x)
    (he : ∀ x, f.app x = (e x).toLinearMap) : E ≅ F where
  hom := f
  inv := (show Hom F E from
    { app := fun x => (e x).symm.toLinearMap
      good := by
        intro t x ht
        obtain ⟨s, hs, hx⟩ := E.charts.extend ((e x).symm (t x))
        have h : f.app x (s x) = t x := by rw [he, hx]; exact (e x).apply_symm_apply _
        apply E.charts.congr hs
        filter_upwards [F.charts.agree (f.good hs) ht h] with y hy
        rw [he] at hy
        exact (e y).eq_symm_apply.mpr hy
      equiv := by
        intro g x y p m
        apply (e y).symm_apply_eq.mpr
        change F.tr g p m = (e y).toLinearMap _
        rw [← he, f.equiv, he]
        exact congrArg (F.tr g p) ((e x).apply_symm_apply m).symm })
  hom_inv_id := by
    apply Hom.ext
    funext x
    apply LinearMap.ext
    intro m
    change (e x).symm (f.app x m) = m
    rw [he]
    exact (e x).symm_apply_apply _
  inv_hom_id := by
    apply Hom.ext
    funext x
    apply LinearMap.ext
    intro m
    change f.app x ((e x).symm m) = m
    rw [he]
    exact (e x).apply_symm_apply _

def tensorMap {J : ESheaf B} (f : E ⟶ F) (h : H ⟶ J) : tensor E H ⟶ tensor F J :=
  tensorOut (fun x => TensorProduct.map (f.app x) (h.app x))
    (fun {_ _ _} hs ht => Tensor.Good.pure (f.good hs) (h.good ht))
    (by intro g x y p m n; rw [TensorProduct.map_tmul, f.equiv, h.equiv]; rfl)

def swap (E F : ESheaf B) : tensor E F ≅ tensor F E :=
  isoOfStalks (tensorOut (fun x => (TensorProduct.comm (B.O x) (E.M x) (F.M x)).toLinearMap)
    (fun {_ _ _} hs ht => Tensor.Good.pure ht hs) (by intros; rfl))
    (fun x => TensorProduct.comm _ _ _) (fun _ => rfl)

def leftUnit (E : ESheaf B) : tensor (unit B) E ≅ E :=
  isoOfStalks (tensorOut (fun x => (TensorProduct.lid (B.O x) (E.M x)).toLinearMap)
    (fun {_ _ _} hc hs => E.scale hc hs)
    (fun g {_ _} p a m => (map_smulₛₗ (E.tr g p) a m).symm))
    (fun _ => TensorProduct.lid _ _) (fun _ => rfl)

def rightUnit (E : ESheaf B) : tensor E (unit B) ≅ E :=
  isoOfStalks (tensorOut (fun x => (TensorProduct.rid (B.O x) (E.M x)).toLinearMap)
    (fun {_ _ _} hs hc => E.scale hc hs)
    (fun g {_ _} p m a => (map_smulₛₗ (E.tr g p) a m).symm))
    (fun _ => TensorProduct.rid _ _) (fun _ => rfl)

def assocAt (E F H : ESheaf B) (x : X) :
    Tensor.T (tensor E F) H x ≃ₗ[B.O x] Tensor.T E (tensor F H) x :=
  TensorProduct.assoc (B.O x) (E.M x) (F.M x) (H.M x)

theorem assoc_good {s t} (hs : Tensor.Good E F s x) (ht : H.charts.good t x) :
    Tensor.Good E (tensor F H) (fun y => assocAt E F H y (s y ⊗ₜ[B.O y] t y)) x := by
  induction hs with
  | zero =>
    simpa using (Tensor.Good.zero (E := E) (F := tensor F H) _)
  | pure h k => exact .pure h (Tensor.Good.pure k ht)
  | add _ _ ih it =>
    simpa only [TensorProduct.add_tmul, map_add] using (ih ht).add (it ht)
  | congr _ he ih =>
    apply (ih ht).congr
    filter_upwards [he] with z hz
    rw [hz]

def reassoc (E F H : ESheaf B) : tensor (tensor E F) H ≅ tensor E (tensor F H) :=
  isoOfStalks (tensorOut (fun x => (assocAt E F H x).toLinearMap)
    (fun {_ _ _} hs ht => assoc_good hs ht) (by
      intro g x y p m n
      change Tensor.T E F x at m
      induction m using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add a b ih it => simp only [map_add, TensorProduct.add_tmul, ih, it]))
    (assocAt E F H) (fun _ => rfl)

end ArithmeticTensor.ESheaf
