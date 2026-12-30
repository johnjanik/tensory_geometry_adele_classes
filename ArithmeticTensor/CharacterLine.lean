module

public import ArithmeticTensor.ContinuousScalars
public import ArithmeticTensor.MonoidalFiber
public import ArithmeticTensor.TropicalTopology

/-!
# A tropical line twisted by a character

The underlying sheaf is the structure sheaf. Transport of germs combines
inverse translation of the argument and multiplication by the character.
A continuous equivariant function gives a morphism from the tensor unit.
-/

@[expose] public section

open CategoryTheory Filter Topology
open scoped ArithmeticTensor
noncomputable section
universe u

namespace ArithmeticTensor.CharacterLine

open ESheaf ContinuousScalars

variable {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X]

abbrev O (x : X) := ↥(stalk TropicalReal x)

/-- A continuous function gives a compatible germ at every point. -/
def ofFunction (f : X → TropicalReal) (h : Continuous f) (x : X) : O x :=
  ⟨↑f, f, Eventually.of_forall fun _ => h.continuousAt, rfl⟩

theorem good_ofFunction (f : X → TropicalReal) (h : Continuous f) (x : X) :
    Good (ofFunction f h) x :=
  ⟨f, Eventually.of_forall fun _ => h.continuousAt, Eventually.of_forall fun _ => rfl⟩

def scalar (x : X) : TropicalReal →+* O x where
  toFun a := ofFunction (fun _ => a) continuous_const x
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable (χ : G →* TropicalRealˣ) {x y : X}

theorem tr_scalar (g : G) (p : g • x = y) (a : TropicalReal) :
    tr TropicalReal g p (scalar x a) = scalar y a := rfl

def twist (g : G) (p : g • x = y) :
    O x →ₛₗ[tr TropicalReal g p] O y where
  toFun m := scalar y (χ g) * tr TropicalReal g p m
  map_add' m n := by rw [map_add, mul_add]
  map_smul' r m := by
    change scalar y _ * tr TropicalReal g p (r * m) = tr TropicalReal g p r * _
    rw [map_mul, mul_left_comm]

/-- The trivial tropical line with the prescribed equivariant structure. -/
abbrev line (χ : G →* TropicalRealˣ) (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    ESheaf (base TropicalReal G X) where
  M := (base TropicalReal G X).O
  charts := (base TropicalReal G X).charts
  zero := (base TropicalReal G X).zero
  add := (base TropicalReal G X).add
  scale := (base TropicalReal G X).mul
  tr g _ _ p := by exact twist χ g p
  tr_one x m := by
    change scalar x (χ 1) * tr TropicalReal 1 (one_smul G x) m = m
    rw [map_one, Units.val_one, map_one, one_mul]
    exact (base TropicalReal G X).tr_one x m
  tr_mul g k x y z p q m := by
    change scalar z (χ k) * tr TropicalReal k q
      (scalar y (χ g) * tr TropicalReal g p m) =
      scalar z (χ (k*g)) * tr TropicalReal (k*g) _ m
    rw [map_mul (tr TropicalReal k q), tr_scalar, ← mul_assoc, map_mul χ, Units.val_mul,
      map_mul (scalar z)]
    exact congrArg _ ((base TropicalReal G X).tr_mul g k p q m)
  tr_good g _ x h :=
    (base TropicalReal G X).mul
      (good_ofFunction (fun _ => (χ g : TropicalReal)) continuous_const x) (tr_good g h)

variable (f : X → TropicalReal) (hc : Continuous f)
    (he : ∀ (g : G) (x : X), f (g • x) = (χ g : TropicalReal) * f x)

include he in
theorem twist_germ (g : G) (p : g • x = y) :
    twist χ g p (ofFunction f hc x) = ofFunction f hc y := by
  apply Subtype.ext
  change ((fun t => (χ g : TropicalReal) * f (g⁻¹ • t)) : Germ (𝓝 y) TropicalReal) = ↑f
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun t => (he g (g⁻¹ • t)).symm.trans (congrArg f (smul_inv_smul g t))

/-- Multiplication by the section, as an arrow in the full sheaf category. -/
def tensor (he : ∀ (g : G) (x : X), f (g • x) = (χ g : TropicalReal) * f x) :
    unit (base TropicalReal G X) ⟶ line χ X where
  app x := LinearMap.toSpanSingleton (O x) (O x) (ofFunction f hc x)
  good {s x} h := (base TropicalReal G X).mul h (good_ofFunction f hc x)
  equiv g {x y} p m := by
    change O x at m
    change tr TropicalReal g p m • ofFunction f hc y =
      twist χ g p (m • ofFunction f hc x)
    rw [map_smulₛₗ, twist_germ χ f hc he]

/-- A trivialization of the evaluated line, independent of the character. -/
def coordinate (x : X) : (line χ X).fiber x ≃ₗ[TropicalReal] TropicalReal :=
  unitEquiv (base TropicalReal G X) x

theorem coordinate_germ (x : X) (m : O x) :
    coordinate χ x ((line χ X).germ x m) = (base TropicalReal G X).ev x m := by
  let B := base TropicalReal G X
  let ev : B.O x →ₛₗ[B.ev x] TropicalReal :=
    { B.ev x with map_smul' := fun r a => map_mul (B.ev x) r a }
  exact desc_germ (E := unit B) (x := x) ev m

theorem coordinate_tensor (x : X) (he : ∀ g x, f (g • x) = (χ g : TropicalReal) * f x) :
    coordinate χ x (fiberMap (tensor χ f hc he) x (unitVec _ x)) = f x := by
  rw [unitVec, fiberMap_germ]
  change coordinate χ x ((line χ X).germ x ((1 : O x) * ofFunction f hc x)) = _
  rw [one_mul, coordinate_germ]
  rfl

theorem coordinate_transport (g : G) (p : g • x = y) (z : (line χ X).fiber x) :
    coordinate χ y ((line χ X).transport g p z) = (χ g : TropicalReal) * coordinate χ x z := by
  let L := line χ X
  let B := base TropicalReal G X
  have e : (coordinate χ y).toLinearMap.comp (L.transport g p) =
      (χ g : TropicalReal) • (coordinate χ x).toLinearMap := by
    apply fiber_ext
    intro m
    change coordinate χ y (L.transport g p (L.germ x m)) =
      (χ g : TropicalReal) * coordinate χ x (L.germ x m)
    rw [transport_germ]
    change O x at m
    have ht : B.ev y (twist χ g p m) = (χ g : TropicalReal) * B.ev x m := by
      let c : B.O y := scalar y (χ g)
      change B.ev y (c * B.tr g p m) = _
      rw [map_mul]
      exact congrArg ((χ g : TropicalReal) * ·) (B.ev_tr g p m)
    exact (coordinate_germ χ y (twist χ g p m)).trans
      (ht.trans (congrArg ((χ g : TropicalReal) * ·) (coordinate_germ χ x m).symm))
  exact LinearMap.congr_fun e z

end ArithmeticTensor.CharacterLine
