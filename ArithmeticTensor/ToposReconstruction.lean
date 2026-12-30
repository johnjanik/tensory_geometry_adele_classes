module

public import ArithmeticTensor.PointGroupoid
public import ArithmeticTensor.PointMonoidal
public import ArithmeticTensor.Tropical
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Sites.Limits

/-! # Reconstruction for semiringed Grothendieck topoi (page 5) -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v

namespace ArithmeticTensor.Topos

open scoped ArithmeticTensor

section

variable {C : Type v} [Category.{0} C] [HasFiniteLimits C] {O : Scalars C}

/-- The page 5 equivalence for the real max-plus semiring. -/
def tropicalReconstruction (p q : Point O TropicalReal) :
    p.TensorIso q ≃ {α : p.inv ≅ q.inv // ∀ a, q.χ (α.hom.app O.obj a) = p.χ a} :=
  Point.reconstruction p q MaxTropical.add_self

end

section Site

variable {D : Type u} [Category.{u} D] {J : GrothendieckTopology D}
  (O : Scalars (Sheaf J (Type u))) {R : Type u} [CommSemiring R]
  (p q : GrothendieckTopology.Point.{u} J)

/-- Equip a point of any small site with a character of its structure stalk. -/
def sitePoint (χ : (p.sheafFiber (A := Type u)).obj O.obj →+* R) : Point O R where
  inv := p.sheafFiber
  χ := χ

/-- Site version. The isomorphism on the right is between Mathlib's
inverse image functors on the full category of sheaves of sets. -/
def siteReconstruction [Nontrivial R] [NoZeroDivisors R] (idem : ∀ a : R, a + a = a)
    (χ : (p.sheafFiber (A := Type u)).obj O.obj →+* R)
    (ψ : (q.sheafFiber (A := Type u)).obj O.obj →+* R) :
    (sitePoint O p χ).TensorIso (sitePoint O q ψ) ≃
      {α : p.sheafFiber (A := Type u) ≅ q.sheafFiber // ∀ a, ψ (α.hom.app O.obj a) = χ a} :=
  Point.reconstruction (sitePoint O p χ) (sitePoint O q ψ) idem

end Site

/-- The small-site version with the coefficients of the manuscript. -/
def tropicalSiteReconstruction {D : Type} [Category.{0} D] {J : GrothendieckTopology D}
    (O : Scalars (Sheaf J (Type))) (p q : GrothendieckTopology.Point.{0} J)
    (χ : (p.sheafFiber (A := Type)).obj O.obj →+* TropicalReal)
    (ψ : (q.sheafFiber (A := Type)).obj O.obj →+* TropicalReal) :
    (sitePoint O p χ).TensorIso (sitePoint O q ψ) ≃
      {α : p.sheafFiber (A := Type) ≅ q.sheafFiber // ∀ a, ψ (α.hom.app O.obj a) = χ a} :=
  siteReconstruction O p q MaxTropical.add_self χ ψ

end ArithmeticTensor.Topos
