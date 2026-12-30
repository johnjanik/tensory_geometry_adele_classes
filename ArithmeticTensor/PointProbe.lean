module

public import ArithmeticTensor.PointDirectImage

/-!
# Testing an isomorphism on arbitrary objects of the topos

A transformation of evaluated fibers pulls V-valued functions on q*X
back to functions on p*X. Test it on the direct image of V at q, then
evaluate. The transpose calculation makes this natural in both X and V
and contravariantly functorial in the transformation.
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

variable {X Y : C} {W : Type u} [AddCommMonoid W] [Module R W]

def probe (η : p.omega ⟶ q.omega) (X : C) (f : q.inv.obj X → V) (t : p.inv.obj X) : V :=
  q.evaluate V (component η (q.star V)
    (p.germ (q.star V) (p.inv.map ((q.read V X).symm f) t)))

theorem probe_pre (η : p.omega ⟶ q.omega) (k : X ⟶ Y)
    (f : q.inv.obj Y → V) (t : p.inv.obj X) :
    probe η X (fun a => f (q.inv.map k a)) t = probe η Y f (p.inv.map k t) := by
  have h : (q.read V X).symm (fun a => f (q.inv.map k a)) =
      k ≫ (q.read V Y).symm f := by
    apply (q.read V X).symm_apply_eq.mpr
    funext a
    rw [read_pre, Equiv.apply_symm_apply]
  unfold probe
  rw [h, p.inv.map_comp_apply]

theorem probe_germ (η : p.omega ⟶ q.omega) (L : q.fiber M →ₗ[R] V)
    (t : p.inv.obj M.obj) :
    probe η M.obj (fun a => L (q.germ M a)) t = L (component η M (p.germ M t)) := by
  change q.evaluate V (component η (q.star V)
    (p.germ (q.star V) (p.inv.map (transpose L).hom t))) = _
  rw [← fiberMap_germ, natural, evaluate_transpose]

theorem probe_linear (η : p.omega ⟶ q.omega) (L : V →ₗ[R] W)
    (f : q.inv.obj X → V) (t : p.inv.obj X) :
    L (probe η X f t) = probe η X (fun a => L (f a)) t := by
  let g := (q.read V X).symm f
  have h : (fun a => L (f a)) =
      fun a => (L.comp (q.evaluate V)) (q.germ (q.star V) (q.inv.map g a)) := by
    funext a
    rw [LinearMap.comp_apply, evaluate_germ, show q.read V X g = f from
      Equiv.apply_symm_apply _ _]
  rw [h, probe_pre η g (fun x => (L.comp (q.evaluate V)) (q.germ (q.star V) x)),
    probe_germ]
  rfl

theorem probe_comp (η : p.omega ⟶ q.omega) (θ : q.omega ⟶ s.omega)
    (f : s.inv.obj X → V) (t : p.inv.obj X) :
    probe η X (probe θ X f) t = probe (η ≫ θ) X f t := by
  let g := (s.read V X).symm f
  let L := (s.evaluate V).comp (component θ (s.star V))
  change probe η X (fun a => L (q.germ (s.star V) (q.inv.map g a))) t = _
  rw [probe_pre η g (fun x => L (q.germ (s.star V) x)), probe_germ]
  rfl

theorem probe_id (f : p.inv.obj X → V) (t : p.inv.obj X) :
    probe (𝟙 p.omega) X f t = f t := by
  change p.evaluate V (p.germ (p.star V) (p.inv.map ((p.read V X).symm f) t)) = _
  rw [evaluate_germ, Equiv.apply_symm_apply]

variable {η : p.omega ≅ q.omega}

theorem Unital.probe_char (h : Unital η) (a : p.inv.obj O.obj) :
    probe η.hom O.obj q.χ a = p.χ a := by
  have he : (⇑q.χ) = fun b => q.unitEval (q.germ (unit O) b) :=
    funext fun b => (q.unitEval_germ b).symm
  rw [he]
  have ht := probe_germ η.hom q.unitEval a
  refine ht.trans ?_
  rw [germ_unit, map_smul, show component η.hom (unit O) p.unitVec = q.unitVec from h,
    map_smul]
  unfold unitVec
  rw [unitEval_germ, map_one, smul_eq_mul, mul_one]

theorem Unital.probe_one (h : Unital η) (t : p.inv.obj X) :
    probe η.hom X (fun _ => (1 : R)) t = 1 := by
  have he : (fun _ : q.inv.obj X => (1 : R)) =
      fun a => q.χ (q.inv.map (1 : X ⟶ O.obj) a) := by
    funext a
    rw [Scalars.eval_one, map_one]
  rw [he, probe_pre, h.probe_char, Scalars.eval_one, map_one]

end Point
end ArithmeticTensor.Topos
