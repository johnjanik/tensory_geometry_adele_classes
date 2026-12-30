module

public import ArithmeticTensor.FiniteLinearization

/-!
# Global frames on the Scaling Site

In a global frame the maps over ordinary open inclusions are ordinary
restriction. Every other transition matrix is forced by the action on
the whole ray. The same argument identifies arbitrary families of
compatible local matrices with the morphisms of the global systems.
-/

@[expose] public section

open CategoryTheory Matrix Opposite
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.FiniteFree.Scaling
open ScalingSite

variable {U V W : Domain}

theorem pull_one (x : functions U) : pull (𝟙 U) x = x :=
  Subtype.ext (funext fun t => congrArg x.val (Subtype.ext (dil_one t.val)))

theorem pull_comp (f : U ⟶ V) (g : V ⟶ W) (x : functions W) :
    pull (f ≫ g) x = pull f (pull g x) :=
  Subtype.ext (funext fun t => congrArg x.val (Subtype.ext (dil_mul g.n f.n t.val)))

theorem pull_factor (f : U ⟶ V) (x : Global) :
    pull f (pull (up V) x) = pull (up U) (Global.act f.n x) := by
  rw [← pull_comp, factor, pull_comp]
  rfl

theorem up_whole : up whole = 𝟙 whole := Hom.ext rfl

theorem map_up {I J : Type} (A : Matrix I J Global) :
    A.map (pull (up whole)) = A := by
  rw [up_whole]
  exact Matrix.ext fun _ _ => pull_one _

theorem map_factor {I J : Type} (f : U ⟶ V) (A : Matrix I J Global) :
    (A.map (pull (up V))).map (pull f) =
      (A.map (Global.act f.n)).map (pull (up U)) :=
  Matrix.ext fun _ _ => pull_factor _ _

variable (X : ScalingFree)

/-- Matrix of the linearization on an arbitrary site arrow. -/
def transition (f : U ⟶ V) : Matrix X.I X.I (functions U) :=
  (X.A f.n).map (pull (up U))

theorem transition_unit (f : U ⟶ V) : IsUnit (transition X f) :=
  (X.unit f.n).map (pull (up U)).mapMatrix

theorem transition_inc (f : U ⟶ V) (h : f.n = 1) : transition X f = 1 := by
  rw [transition, h, X.one, System.map_one_mat]

theorem transition_scale (n : ℕ+) : transition X (scale n) = X.A n :=
  map_up _

theorem transition_comp (f : U ⟶ V) (g : V ⟶ W) :
    transition X (f ≫ g) = transition X f * (transition X g).map (pull f) := by
  unfold transition
  rw [comp_n, mul_comm, X.mul, Matrix.map_mul, map_factor]

/-- The converse. Every system of linearizations in a global frame
on the open sets is recovered from its restrictions to the whole ray. -/
structure Frame where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  A {U V : Domain} (f : U ⟶ V) : Matrix I I (functions U)
  unit {U V : Domain} (f : U ⟶ V) : IsUnit (A f)
  inc {U V : Domain} (f : U ⟶ V) (h : f.n = 1) : A f = 1
  comp {U V W : Domain} (f : U ⟶ V) (g : V ⟶ W) :
    A (f ≫ g) = A f * (A g).map (pull f)

attribute [instance] Frame.fin Frame.dec

def frame : Frame where
  I := X.I
  A := transition X
  unit := transition_unit X
  inc := transition_inc X
  comp := transition_comp X

def Frame.system (F : Frame) : ScalingFree where
  I := F.I
  A n := F.A (scale n)
  unit n := F.unit _
  one := F.inc _ rfl
  mul m n := by
    have e : scale (m*n) = scale m ≫ scale n := Hom.ext (mul_comm m n)
    rw [e, F.comp]
    rfl

theorem Frame.recover (F : Frame) (f : U ⟶ V) : F.A f = transition F.system f := by
  have h := congrArg (fun k : U ⟶ whole => F.A k) (factor f)
  rw [F.comp, F.comp, F.inc (up U) rfl, F.inc (up V) rfl, System.map_one_mat,
    Matrix.mul_one, Matrix.one_mul] at h
  exact h

def frames : ScalingFree ≃ Frame where
  toFun := frame
  invFun := Frame.system
  left_inv Y := by
    have h : (frame Y).system.A = Y.A := funext (transition_scale Y)
    cases Y
    unfold frame Frame.system
    congr 1
  right_inv F := by
    have h : @Frame.A (frame F.system) = @Frame.A F := by
      funext U V f
      exact (F.recover f).symm
    cases F
    unfold frame Frame.system
    congr 1

variable (Y : ScalingFree)

def Compatible (B : ∀ U : Domain, Matrix Y.I X.I (functions U)) : Prop :=
  ∀ {U V : Domain} (f : U ⟶ V), B U * transition X f = transition Y f * (B V).map (pull f)

def localMaps : (X ⟶ Y) ≃ {B // Compatible X Y B} where
  toFun g := ⟨fun U => g.mat.map (pull (up U)), fun {U V} f => by
    unfold transition
    rw [map_factor, ← Matrix.map_mul, g.comm, Matrix.map_mul]⟩
  invFun B := ⟨B.val whole, fun n => by
    have e := B.property (scale n)
    rw [transition_scale, transition_scale] at e
    exact e⟩
  left_inv g := System.Hom.ext (map_up g.mat)
  right_inv B := by
    apply Subtype.ext
    funext U
    have e := B.property (up U)
    rw [transition_inc _ _ rfl, transition_inc _ _ rfl, Matrix.mul_one, Matrix.one_mul] at e
    exact e.symm

variable {X Y}

def restrictVec (X : ScalingFree) (f : U ⟶ V) (v : X.I → functions V) : X.I → functions U :=
  transition X f *ᵥ (pull f ∘ v)

theorem restrictVec_comp (f : U ⟶ V) (g : V ⟶ W) (v : X.I → functions W) :
    restrictVec X (f ≫ g) v = restrictVec X f (restrictVec X g v) := by
  have h : pull f ∘ restrictVec X g v =
      (transition X g).map (pull f) *ᵥ (pull (f ≫ g) ∘ v) := by
    rw [show pull (f ≫ g) ∘ v = pull f ∘ (pull g ∘ v) from funext fun i => pull_comp f g (v i)]
    exact funext fun _ => RingHom.map_mulVec _ _ _ _
  rw [restrictVec, restrictVec, transition_comp, h, mulVec_mulVec]

def sections (X : ScalingFree) : Domainᵒᵖ ⥤ Type where
  obj U := X.I → functions U.unop
  map f := ↾(restrictVec X f.unop)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro v
    change restrictVec X (𝟙 _) v = v
    rw [restrictVec, transition_inc _ _ rfl, one_mulVec]
    exact funext fun _ => pull_one _
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => restrictVec_comp _ _ _

end ArithmeticTensor.FiniteFree.Scaling
