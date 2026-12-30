module

public import ArithmeticTensor.ScalingGeometric
public import ArithmeticTensor.ScalingScalars

/-!
# The evaluation character on a Scaling Site stalk

Evaluate an integral-slope section at the location of its label. The
formula is invariant under pullback along any dilation, so it descends
to the stalk. All maps of models preserve the resulting character.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.ScalingSite.Model

open SiteGeometry

variable (A : Model) {U V : Domain}

abbrev stalk (P : Sets) := (A.point.sheafFiber (A := Type)).obj P

def atLabel (x : A.fiber.obj U) : U.opens := ⟨A.place x.val, x.property⟩

theorem atLabel_map (f : U ⟶ V) (x : A.fiber.obj U) :
    A.atLabel (A.fiber.map f x) = f.act (A.atLabel x) :=
  Subtype.ext (A.place_times f.n x.val)

def evaluate : A.stalk scalars.obj ⟶ TropicalReal :=
  A.point.presheafFiberDesc (P := scalars.obj.obj)
    (fun _ x => ↾fun s => s.val (A.atLabel x)) (by
      intro U V f x
      apply ConcreteCategory.hom_ext
      intro s
      exact congrArg s.val (A.atLabel_map f x).symm)

theorem evaluate_germ (x : A.fiber.obj U) (s : functions U) :
    A.evaluate (germ A.point scalars.obj.obj (X := U) x s) = s.val (A.atLabel x) :=
  ConcreteCategory.congr_hom (A.point.toPresheafFiber_presheafFiberDesc
    (P := scalars.obj.obj) (fun _ y => ↾fun b => b.val (A.atLabel y)) _ U x) s

theorem evaluate_map {P : Sets} (f : P ⟶ scalars.obj) (x : A.fiber.obj U)
    (a : P.obj.obj (op U)) :
    A.evaluate (A.point.sheafFiber.map f (germ A.point P.obj (X := U) x a)) =
      (f.hom.app (op U) a).val (A.atLabel x) :=
  (congrArg (fun t => A.evaluate t) (A.point.toPresheafFiber_naturality_apply f.hom U x a)).trans
    (A.evaluate_germ x _)

theorem evaluate_const (f : scalars.obj ⟶ scalars.obj) (b : TropicalReal)
    (h : ∀ U : Domain, ∀ s : functions U, ∀ x : U.opens, (f.hom.app (op U) s).val x = b) :
    A.evaluate (A.point.sheafFiber.map f (0 : A.stalk scalars.obj)) = b := by
  obtain ⟨U, x, a, e⟩ := A.point.toPresheafFiber_jointly_surjective
    (P := scalars.obj.obj) (0 : A.stalk scalars.obj)
  exact (congrArg (fun s => A.evaluate (A.point.sheafFiber.map f s)) e.symm).trans
    ((A.evaluate_map f (U := U) x a).trans (h U a _))

/-- The tropical point of the manuscript, before identifying the stalk
with a presentation by slopes. -/
def character : A.stalk scalars.obj →+* TropicalReal where
  toFun := A.evaluate
  map_zero' := by
    have h := A.evaluate_const 0 0 (fun _ _ _ => rfl)
    rwa [Topos.Scalars.eval_zero] at h
  map_one' := by
    have h := A.evaluate_const 1 1 (fun _ _ _ => rfl)
    rwa [Topos.Scalars.eval_one] at h
  map_add' a b := by
    obtain ⟨P, t, f, g, rfl, rfl⟩ := Topos.samples₂ A.point.sheafFiber a b
    rw [← Topos.Scalars.eval_add]
    obtain ⟨U, x, s, rfl⟩ := A.point.toPresheafFiber_jointly_surjective (P := P.obj) t
    exact (A.evaluate_map (f + g) (U := U) x s).trans
      (congrArg₂ (· + ·) (A.evaluate_map f (U := U) x s) (A.evaluate_map g (U := U) x s)).symm
  map_mul' a b := by
    obtain ⟨P, t, f, g, rfl, rfl⟩ := Topos.samples₂ A.point.sheafFiber a b
    rw [← Topos.Scalars.eval_mul]
    obtain ⟨U, x, s, rfl⟩ := A.point.toPresheafFiber_jointly_surjective (P := P.obj) t
    exact (A.evaluate_map (f * g) (U := U) x s).trans
      (congrArg₂ (· * ·) (A.evaluate_map f (U := U) x s) (A.evaluate_map g (U := U) x s)).symm

theorem character_germ (x : A.fiber.obj U) (s : functions U) :
    A.character (germ A.point scalars.obj.obj (X := U) x s) = s.val (A.atLabel x) :=
  A.evaluate_germ x s

abbrev inverseImage : Sets ⥤ Type := A.point.sheafFiber

def valued : Topos.Point scalars TropicalReal := Topos.sitePoint scalars A.point A.character

variable {A B : Model}

def fibers : Model ⥤ Sets ⥤ Type := points ⋙ inverseImages topology

def fullyFaithful : fibers.FullyFaithful :=
  (Functor.FullyFaithful.ofFullyFaithful points).comp (inverseImagesFullyFaithful topology)

theorem character_map (f : A ⟶ B) (t : A.stalk scalars.obj) :
    B.character ((fibers.map f).app scalars.obj t) = A.character t := by
  obtain ⟨U, x, s, rfl⟩ := A.point.toPresheafFiber_jointly_surjective (P := scalars.obj.obj) t
  refine (congrArg B.character (change_germ (points.map f).unop scalars.obj.obj x s)).trans ?_
  have he : B.atLabel ((transform f).app U x) = A.atLabel x :=
    Subtype.ext (f.place_eq x.val)
  exact (B.character_germ ((transform f).app U x) s).trans
    ((congrArg s.val he).trans (A.character_germ (U := U) x s).symm)

theorem character_natural (η : A.inverseImage ⟶ B.inverseImage) (t : A.stalk scalars.obj) :
    B.character (η.app scalars.obj t) = A.character t := by
  obtain ⟨f, hf⟩ := fullyFaithful.homEquiv (X := A) (Y := B) |>.surjective η
  exact (congrArg (fun k : A.inverseImage ⟶ B.inverseImage =>
    B.character (k.app scalars.obj t)) hf.symm).trans (character_map f t)

end ArithmeticTensor.ScalingSite.Model
