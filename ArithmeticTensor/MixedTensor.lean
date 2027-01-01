module

public import ArithmeticTensor.TensorDescent

/-!
# Mixed tensors and maps of equivariant sheaves

For finite locally free E, the canonical contraction Eᵛ ⊗ F → Hom(E,F)
is invertible locally. The inverse uses a frame in the proof of locality
only. Neither the tensor nor the descended map depends on that choice.
-/

@[expose] public section

open Filter Topology CategoryTheory
open scoped TensorProduct
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}
  {E F : ESheaf B} {x y : X}

variable [ContinuousConstSMul G X]

namespace Mixed

variable (hE : finiteLocallyFree B E) (F : ESheaf B)

/-- The rank-one operator associated to a covector and a vector. -/
def contract (x : X) :
    (tensor (dual hE) F).M x →ₗ[B.O x] (E.M x →ₗ[B.O x] F.M x) :=
  TensorProduct.lift LinearMap.smulRightₗ

theorem contract_pure (l : DualAt E x) (b : F.M x) (a : E.M x) :
    contract hE F x (l ⊗ₜ[B.O x] b) a = l a • b := rfl

/-- Transport in the source and target makes contraction commute. -/
theorem contract_tr (g : G) (p : g • x = y)
    (t : (tensor (dual hE) F).M x) (a : E.M x) :
    contract hE F y ((tensor (dual hE) F).tr g p t) (E.tr g p a) =
      F.tr g p (contract hE F x t a) := by
  change DualAt E x ⊗[B.O x] F.M x at t
  induction t using TensorProduct.inductionOn with
  | tmul l b =>
    change Dual.push E g p l (E.tr g p a) • F.tr g p b = F.tr g p (l a • b)
    rw [Dual.push_apply, map_smulₛₗ]
  | add _ _ ih it =>
    simp only [map_add, LinearMap.add_apply, ih, it]

theorem contract_good {s t} (hs : (tensor (dual hE) F).charts.good s x)
    (ht : E.charts.good t x) :
    F.charts.good (fun y => contract hE F y (s y) (t y)) x := by
  change Tensor.Good (dual hE) F s x at hs
  induction hs with
  | zero => simpa using F.zero _
  | @pure a b x ha hb =>
    exact F.scale ((show Dual.Good E a x from ha).self_of_nhds t ht) hb
  | add _ _ ih it =>
    simpa only [map_add, LinearMap.add_apply] using F.add (ih ht) (it ht)
  | congr _ he ih =>
    exact F.charts.congr (ih ht) (he.mono fun y h => by rw [h])

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : LocalFrame E ι}

theorem contract_sum (hl : L.Valid x) (u : E.M x →ₗ[B.O x] F.M x) :
    contract hE F x (∑ i, L.coord i x ⊗ₜ[B.O x] u (L.vec i x)) = u := by
  apply LinearMap.ext
  intro a
  rw [map_sum, LinearMap.sum_apply]
  conv_rhs => rw [← hl.expand a, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul u _ _).symm

theorem sum_contract (hl : L.Valid x) (t : (tensor (dual hE) F).M x) :
    ∑ i, L.coord i x ⊗ₜ[B.O x] contract hE F x t (L.vec i x) = t := by
  change DualAt E x ⊗[B.O x] F.M x at t
  induction t using TensorProduct.inductionOn with
  | tmul l b =>
    conv_rhs => rw [← hl.dual_expand l, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun i _ => (TensorProduct.smul_tmul _ _ _).symm
  | add _ _ ih it =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib, ih, it]

/-- The canonical map is a linear equivalence on every stalk. -/
def equiv (x : X) :
    (tensor (dual hE) F).M x ≃ₗ[B.O x] (E.M x →ₗ[B.O x] F.M x) := by
  apply LinearEquiv.ofBijective (contract hE F x)
  obtain ⟨n, L, hl⟩ := LocalFrame.exists_at hE x
  have h := hl.self_of_nhds
  refine ⟨fun a b hab => ?_, fun u => ⟨_, contract_sum hE F h u⟩⟩
  exact (sum_contract hE F h a).symm.trans (by rw [hab]; exact sum_contract hE F h b)

theorem inverse_good (f : E ⟶ F) (x : X) :
    (tensor (dual hE) F).charts.good (fun y => (equiv hE F y).symm (f.app y)) x := by
  obtain ⟨n, L, hl⟩ := LocalFrame.exists_at hE x
  let s (i : Fin n) (y : X) := L.coord i y ⊗ₜ[B.O y] f.app y (L.vec i y)
  have hs (i) : (tensor (dual hE) F).charts.good (s i) x := by
    have hc : Dual.Good E (L.coord i) x := hl.mono fun y hy _ ha => hy.read i ha
    exact Tensor.Good.pure hc (f.good (hl.self_of_nhds.good i))
  apply (tensor (dual hE) F).charts.congr
    (LocalFrame.good_sum (s := s) Finset.univ (fun i _ => hs i))
  filter_upwards [hl] with y hy
  exact (equiv hE F y).eq_symm_apply.mpr (contract_sum hE F hy (f.app y))

theorem inverse_invariant (f : E ⟶ F) :
    (tensor (dual hE) F).Invariant (fun x => (equiv hE F x).symm (f.app x)) := by
  intro g x
  apply (equiv hE F (g • x)).symm_apply_eq.mpr
  apply LinearMap.ext
  intro m
  obtain ⟨a, rfl⟩ := E.tr_surjective g (rfl : g • x = g • x) m
  rw [f.equiv]
  exact ((contract_tr hE F g rfl _ a).trans
    (congrArg (F.tr g rfl) (LinearMap.congr_fun
      ((equiv hE F x).apply_symm_apply (f.app x)) a))).symm

/-- Contract a quotient tensor to an equivariant map. -/
def toMap (t : unit B ⟶ tensor (dual hE) F) : E ⟶ F where
  app x := contract hE F x (underlying t x)
  good {_ x} hs := contract_good hE F (underlying_good t x) hs
  equiv g {x y} p a := by
    rw [underlying_equiv t g p]
    exact contract_tr hE F g p _ a

/-- The inverse constructs a tensor by the intrinsic inverse on each stalk. -/
def ofMap (f : E ⟶ F) : unit B ⟶ tensor (dual hE) F :=
  ofInvariant _ (inverse_good hE F f) (inverse_invariant hE F f)

theorem underlying_ofMap (f : E ⟶ F) (x : X) :
    underlying (ofMap hE F f) x = (equiv hE F x).symm (f.app x) :=
  underlying_ofInvariant _ (inverse_good hE F f) (inverse_invariant hE F f) x

def tensorHomEquiv : (unit B ⟶ tensor (dual hE) F) ≃ (E ⟶ F) where
  toFun := toMap hE F
  invFun := ofMap hE F
  left_inv t := unit_hom_ext fun x => (underlying_ofMap hE F _ x).trans
    ((equiv hE F x).symm_apply_apply (underlying t x))
  right_inv f := by
    apply Hom.ext
    funext x
    change equiv hE F x (underlying (ofMap hE F f) x) = f.app x
    rw [underlying_ofMap, LinearEquiv.apply_symm_apply]

end Mixed

omit [ContinuousConstSMul G X] in
/-- Descent for maps of arbitrary underlying sheaves. A family must
preserve local sections and intertwine the transports. -/
theorem map_descends_iff (f : ∀ x, E.M x →ₗ[B.O x] F.M x) :
    (∃! t : E ⟶ F, ∀ x, t.app x = f x) ↔
      (∀ s x, E.charts.good s x → F.charts.good (fun y => f y (s y)) x) ∧
      ∀ (g : G) (x : X) (m : E.M x), f (g • x) (E.tr g rfl m) = F.tr g rfl (f x m) := by
  constructor
  · rintro ⟨t, ht, _⟩
    rw [← funext ht]
    exact ⟨fun _ _ hs => t.good hs, fun g _ _ => t.equiv g rfl _⟩
  · rintro ⟨hg, he⟩
    have h (g : G) {x y : X} (p : g • x = y) (a : E.M x) :
        f y (E.tr g p a) = F.tr g p (f x a) := by
      subst y
      exact he _ _ _
    exact ⟨(⟨f, fun {_ _} hs => hg _ _ hs, h⟩ : Hom E F), fun _ => rfl,
      fun _ ht => Hom.ext (funext ht)⟩

/-- Mixed powers use inverse transport on their inputs. This expresses
the page 2 criterion without choosing bases on either side. -/
theorem mixed_descends_iff (hE : finiteLocallyFree B E)
    (f : ∀ x, E.M x →ₗ[B.O x] F.M x) :
    (∃! t : unit B ⟶ tensor (dual hE) F,
      ∀ x, Mixed.contract hE F x (underlying t x) = f x) ↔
      (∀ s x, E.charts.good s x → F.charts.good (fun y => f y (s y)) x) ∧
      ∀ (g : G) (x : X) (m : E.M x), f (g • x) (E.tr g rfl m) = F.tr g rfl (f x m) := by
  rw [← map_descends_iff f]
  let e := Mixed.tensorHomEquiv hE F
  change (∃! t, ∀ x, (e t).app x = f x) ↔ _
  constructor
  · rintro ⟨t, ht, hu⟩
    refine ⟨e t, ht, ?_⟩
    intro u h
    obtain ⟨a, rfl⟩ := e.surjective u
    exact congrArg e (hu a h)
  · rintro ⟨u, h, hu⟩
    obtain ⟨a, rfl⟩ := e.surjective u
    exact ⟨a, h, fun t ht => e.injective (hu (e t) ht)⟩

namespace Word

variable {I : Type*} (D : I → ESheaf B)

/-- Between two words in labelled factors, use the diagonal actions on
the source and target. Only the input needs a finite local frame. -/
theorem mixed_descends_iff (p q : Word I) (hp : finiteLocallyFree B (p.obj D))
    (f : ∀ x, (p.obj D).M x →ₗ[B.O x] (q.obj D).M x) :
    (∃! t : unit B ⟶ tensor (dual hp) (q.obj D),
      ∀ x, Mixed.contract hp (q.obj D) x (underlying t x) = f x) ↔
      (∀ s x, (p.obj D).charts.good s x →
        (q.obj D).charts.good (fun y => f y (s y)) x) ∧
      ∀ (g : G) (x : X) (m : (p.obj D).M x),
        f (g • x) (p.diagonal D g rfl m) = q.diagonal D g rfl (f x m) := by
  simp only [diagonal_eq]
  exact ESheaf.mixed_descends_iff hp f

end Word

end ArithmeticTensor.ESheaf
