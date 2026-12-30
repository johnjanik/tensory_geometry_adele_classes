module

public import ArithmeticTensor.FiniteQuotients

/-!
# Tensor symmetries on the character-weighted objects (page 7)

The profinite coordinate acts on the finite set, and an arbitrary
additive map on the character group acts by scalar translation.
-/

@[expose] public section

open Matrix Equiv
open scoped ArithmeticTensor Kronecker
noncomputable section

namespace ArithmeticTensor.FiniteFree

variable {G : Type} [AddCommGroup G]

abbrev Params (G : Type) [AddCommGroup G] := Hat × Multiplicative (W G →+ ℝ)

namespace Weighted

def sym (C : Weighted G) (z : Params G) : (Matrix C.I C.I TropicalReal)ˣ :=
  monoUnit (Hat.action C.p z.1) (fun i => unitT (z.2.toAdd (C.w i)))

theorem sym_val (C : Weighted G) (z : Params G) :
    (C.sym z).val = mono (Hat.action C.p z.1) (fun i => valT (z.2.toAdd (C.w i))) := rfl

theorem sym_mul (C : Weighted G) (z t : Params G) :
    C.sym (z*t) = C.sym z * C.sym t := by
  apply Units.ext
  simp only [Units.val_mul, sym_val, mono_mul_mono, Prod.fst_mul, Prod.snd_mul, map_mul,
    toAdd_mul, AddMonoidHom.add_apply, inv_hat, valT_add]

theorem sym_tensor (C E : Weighted G) (z : Params G) :
    ((C.tensor E).sym z).val = (C.sym z).val ⊗ₖ (E.sym z).val := by
  rw [sym_val, sym_val, sym_val, mono_kron, tensor_hat]
  exact congrArg (mono _) (funext fun i =>
    (congrArg valT (map_add z.2.toAdd (C.w i.1) (E.w i.2))).trans (valT_add _ _))

theorem sym_natural [LinearOrder G] [IsOrderedAddMonoid G] [DivisibleWeights G]
    (r : MaxPlus G →+* TropicalReal) (z : Params G)
    {C E : Weighted G} {B : Matrix E.I C.I (MaxPlus G)} (h : Intertwines C E B) :
    (E.sym z).val * B.map r = B.map r * (C.sym z).val := by
  obtain ⟨d,hc,he,_⟩ := Hat.simultaneous z.1 (Hat.kernel C.p) (Hat.kernel E.p) (Hat.kernel C.p)
  rw [sym_val, sym_val, Hat.action_eq _ _ hc, Hat.action_eq _ _ he]
  ext i j
  obtain ⟨i,rfl⟩ := (E.p d).surjective i
  rw [mono_mul, mul_mono, invariant, invariant, Matrix.map_apply, Matrix.map_apply,
    equivariant h]
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  by_cases e : B i j = 0
  · rw [e, map_zero, zero_mul, mul_zero]
  · rw [same_weight h e, mul_comm]

theorem sym_injective {z t : Params G} (h : ∀ C : Weighted G, C.sym z = C.sym t) : z = t := by
  have k (C : Weighted G) := mono_eq
    (fun i => (unitT (z.2.toAdd (C.w i))).ne_zero) (congrArg Units.val (h C))
  apply Prod.ext
  · apply Hat.ext
    intro N
    have e := DFunLike.congr_fun (k (regular G N)).1 (1 : Q N)
    rw [regular_hat, regular_hat, mul_one, mul_one] at e
    exact e
  · apply Multiplicative.toAdd.injective
    exact AddMonoidHom.ext fun w => valT_injective (congrFun (k (line w)).2 ())

/-- Only linearizations of weight-preserving set maps and the tensor
equation are needed for uniqueness. Existence uses all intertwiners. -/
structure Family (G : Type) [AddCommGroup G] where
  app (C : Weighted G) : (Matrix C.I C.I TropicalReal)ˣ
  natural {C E : Weighted G} (f : C.I → E.I)
    (hp : ∀ d i, f (C.p d i) = E.p d (f i)) (hw : ∀ i, E.w (f i) = C.w i) :
      (app E).val * lin (R := TropicalReal) f = lin (R := TropicalReal) f * (app C).val
  tensor (C E : Weighted G) : (app (C.tensor E)).val = (app C).val ⊗ₖ (app E).val

namespace Family
variable (a : Family G) (C : Weighted G)

def coords : Perm C.I × (C.I → TropicalRealˣ) :=
  ((isUnit_iff_monomial _).mp (a.app C).isUnit).exists.choose

theorem shape : (a.app C).val = mono (a.coords C).1 (fun i => ↑((a.coords C).2 i)) :=
  ((isUnit_iff_monomial _).mp (a.app C).isUnit).exists.choose_spec

def move := (a.coords C).1
def cost (i : C.I) : ℝ := logT ((a.coords C).2 (a.move C i))

theorem transport {E : Weighted G} (f : C.I → E.I)
    (hp : ∀ d i, f (C.p d i) = E.p d (f i)) (hw : ∀ i, E.w (f i) = C.w i)
    (i : C.I) :
    a.move E (f i) = f (a.move C i) ∧ a.cost E (f i) = a.cost C i := by
  have e := congrFun₂ (a.natural f hp hw) (a.move E (f i)) i
  rw [shape, shape, mul_lin, mul_mono, mono_apply, lin_apply] at e
  change (if a.move E (f i) = a.move E (f i) then _ else _) =
    (if a.move E (f i) = f (a.move C i) then _ else _) * _ at e
  rw [ite_eq_left rfl] at e
  split at e
  · next h =>
    rw [one_mul] at e
    exact ⟨h, congrArg logT (Units.ext e)⟩
  · rw [zero_mul] at e
    exact (((a.coords E).2 _).ne_zero e).elim

theorem pair (E : Weighted G) (i : C.I) (j : E.I) :
    a.move (C.tensor E) (i,j) = (a.move C i, a.move E j) ∧
      a.cost (C.tensor E) (i,j) = a.cost C i + a.cost E j := by
  have e := a.tensor C E
  rw [shape, shape, shape, mono_kron] at e
  obtain ⟨p,w⟩ := mono_eq (fun i => ((a.coords (C.tensor E)).2 i).ne_zero) e
  have hp : a.move (C.tensor E) (i,j) = (a.move C i, a.move E j) := DFunLike.congr_fun p _
  refine ⟨hp, ?_⟩
  unfold cost
  rw [hp, ← logT_mul]
  exact congrArg logT (Units.ext (congrFun w _))
def profinite : Hat :=
  Hat.mk (fun N => a.move (regular G N) (1 : Q N)) (by
    intro N M h
    let f := QuotientGroup.map N.toSubgroup M.toSubgroup (MonoidHom.id D) h
    have e := (a.transport (regular G N) (E := regular G M) f (by
      intro d i
      rw [regular_act, regular_act, map_mul]
      rfl) (fun _ => rfl) 1).1
    rw [map_one] at e
    exact e.symm)

def scalar : W G →+ ℝ :=
  AddMonoidHom.mk' (fun w => a.cost (line w) ()) fun w v => by
    let C := (line w).tensor (line v)
    have e := (a.transport C (E := line (w+v)) (fun _ => ()) (fun _ _ => rfl)
      (fun _ => rfl) ((),())).2
    exact e.trans (a.pair (line w) (line v) () ()).2

def params : Params G := (a.profinite, .ofAdd a.scalar)

theorem regular_cost (N : Index) (i : Q N) : a.cost (regular G N) i = 0 := by
  have e := (a.transport (regular G N) (E := line (0 : W G)) (fun _ => ())
    (fun _ _ => rfl) (fun _ => rfl) i).2
  exact e.symm.trans (map_zero a.scalar)

/-- Test the component at i by mapping the regular quotient of its
permutation action, tensored by its character line, onto its orbit. -/
theorem orbit (i : C.I) :
    a.move C i = Hat.action C.p a.profinite i ∧ a.cost C i = a.scalar (C.w i) := by
  let N := Hat.kernel C.p
  let U := regular G N
  let L := line (C.w i)
  let f : (U.tensor L).I → C.I := fun x => Hat.onQuotient C.p x.1 i
  have hp (d : D) (x : (U.tensor L).I) : f ((U.tensor L).p d x) = C.p d (f x) := by
    change Hat.onQuotient C.p (QuotientGroup.mk' N.toSubgroup d * x.1) i = _
    rw [map_mul]
    rfl
  have hw (x : (U.tensor L).I) : C.w (f x) = (U.tensor L).w x := by
    change C.w (Hat.onQuotient C.p x.1 i) = 0 + C.w i
    rw [zero_add]
    obtain ⟨d,h⟩ := QuotientGroup.mk'_surjective N.toSubgroup x.1
    rw [← h]
    exact C.invariant d i
  obtain ⟨p,w⟩ := a.transport (U.tensor L) (E := C) f hp hw (1,())
  have hi : f (1,()) = i := by
    change Hat.onQuotient C.p 1 i = i
    rw [map_one]; rfl
  rw [hi, (a.pair U L 1 ()).1] at p
  rw [hi, (a.pair U L 1 ()).2, a.regular_cost, zero_add] at w
  exact ⟨p,w⟩

theorem reconstruct : a.app C = C.sym a.params := by
  apply Units.ext
  rw [a.shape, sym_val]
  have e : (a.coords C).1 = Hat.action C.p a.params.1 :=
    Equiv.ext fun i => (a.orbit C i).1
  rw [e]
  congr 1
  funext j
  obtain ⟨i,rfl⟩ := (a.move C).surjective j
  have h := (a.orbit C i).2
  rw [(a.orbit C i).1, show C.w (Hat.action C.p a.profinite i) = C.w i from by
    obtain ⟨d,hd⟩ := Hat.representative C.p a.profinite
    rw [hd, C.invariant]]
  have he := congrArg valT h
  unfold cost at he
  rw [valT_logT, (a.orbit C i).1] at he
  exact he

end Family
end Weighted
end ArithmeticTensor.FiniteFree
