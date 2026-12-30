module

public import ArithmeticTensor.Fiber
public import ArithmeticTensor.Free

/-!
# Sections give equivariant maps out of the free sheaves

A section over U is translated to each gU. The resulting map P_U → E
is the comparison needed to recover the action on every component.
-/

@[expose] public section

open Filter Topology CategoryTheory
open TopologicalSpace Finsupp
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf.Free

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}
variable [ContinuousConstSMul G X] {U : Opens X} {x y : X} {E : ESheaf B}

def translate (E : ESheaf B) (s : ∀ x, E.M x) (g : G) (y : X) : E.M y :=
  E.tr g (smul_inv_smul g y) (s (g⁻¹ • y))

omit [ContinuousConstSMul G X] in
theorem translate_eq (s : ∀ x, E.M x) {g : G} (p : g • x = y) :
    translate E s g y = E.tr g p (s x) := by
  have he : x = g⁻¹ • y := (smul_eq_iff_eq_inv_smul g).mp p
  subst x
  rfl

def send (E : ESheaf B) (U : Opens X) (s : ∀ x, E.M x) (x : X) :
    Stalk B U x →ₗ[B.O x] E.M x :=
  Finsupp.linearCombination (B.O x) fun i : Label G U x => translate E s i.val x

omit [ContinuousConstSMul G X] in
theorem send_single (s : ∀ x, E.M x) (i : Label G U x) (a : B.O x) :
    send E U s x (single i a) = a • translate E s i.val x :=
  Finsupp.linearCombination_single _ _ _

theorem send_good (s : ∀ x, E.M x) (hs : ∀ x ∈ U, E.charts.good s x)
    {v} (hv : Good B U v x) : E.charts.good (fun y => send E U s y (v y)) x := by
  induction hv with
  | zero => simpa using E.zero _
  | basic g ha h =>
    apply E.charts.congr (E.scale ha (E.tr_good g (hs _ h)))
    filter_upwards [mem_near h] with y hy
    rw [atom_of_mem hy, send_single]
    rfl
  | add _ _ ih it => simpa only [map_add] using E.add ih it
  | congr _ he ih => exact E.charts.congr ih (he.mono fun y h => congrArg (send E U s y) h)

omit [ContinuousConstSMul G X] in
theorem send_equiv (s : ∀ x, E.M x) (g : G) (p : g • x = y) (v : Stalk B U x) :
    send E U s y (push B U g p v) = E.tr g p (send E U s x v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w ih it => simp only [map_add, ih, it]
  | single i a =>
    rw [push_single, send_single, send_single, map_smulₛₗ]
    have q : (g * i.val) • (i.val⁻¹ • x) = y := by
      rw [mul_smul, smul_inv_smul, p]
    change _ • translate E s (g * i.val) y = _
    rw [translate_eq s q]
    unfold translate
    rw [E.tr_mul]

/-- Send the generator above the identity to the given local section. -/
def fromSection (E : ESheaf B) (U : Opens X) (s : ∀ x, E.M x)
    (hs : ∀ x ∈ U, E.charts.good s x) : P B U ⟶ E :=
  (⟨send E U s, fun {_ _} h => send_good s hs h,
    fun g _ _ p v => send_equiv s g p v⟩ : Hom (P B U) E)

/-- The label vector in the evaluated fiber. -/
def basis (B : Scalars R G X) (i : Label G U x) : (P B U).fiber x :=
  (P B U).germ x (single i 1)

theorem map_basis (s : ∀ x, E.M x) (hs : ∀ x ∈ U, E.charts.good s x) (i : Label G U x) :
    fiberMap (fromSection E U s hs) x (basis B i) = E.germ x (translate E s i.val x) := by
  rw [basis, fiberMap_germ]
  change E.germ x (send E U s x (single i 1)) = _
  rw [send_single, one_smul]

theorem transport_basis (g : G) (p : g • x = y) (i : Label G U x) :
    (P B U).transport g p (basis B i) = basis B (move g p i) := by
  rw [basis, transport_germ]
  change (P B U).germ y (push B U g p (single i 1)) = _
  rw [push_single, map_one]
  rfl

def aug (B : Scalars R G X) (U : Opens X) : P B U ⟶ unit B :=
  fromSection (unit B) U (fun _ => 1) (fun x _ => B.one x)

theorem aug_basis (i : Label G U x) :
    fiberMap (aug B U) x (basis B i) = (unit B).germ x 1 := by
  rw [aug, map_basis]
  exact congrArg ((unit B).germ x) (map_one (B.tr i.val (smul_inv_smul i.val x)))

def allLabel (g : G) (x : X) : Label G ⊤ x := ⟨g, Set.mem_univ _⟩

/-- The inclusion of the translates of U into all translates of X. -/
def inclusion (B : Scalars R G X) (U : Opens X) : P B U ⟶ P B ⊤ :=
  fromSection (P B ⊤) U (fun x => single (allLabel (1 : G) x) 1) (by
    intro x _
    apply Good.congr (.basic 1 (B.one x) (Set.mem_univ _))
    exact Eventually.of_forall fun y => atom_of_mem (Set.mem_univ _) _)

theorem inclusion_basis (i : Label G U x) :
    fiberMap (inclusion B U) x (basis B i) = basis B (allLabel i.val x) := by
  rw [inclusion, map_basis]
  change (P B ⊤).germ x (push B ⊤ i.val (smul_inv_smul i.val x)
    (single (allLabel 1 _) 1)) = _
  rw [push_single, map_one, show move i.val (smul_inv_smul i.val x) (allLabel 1 _) =
    allLabel i.val x from Subtype.ext (mul_one i.val)]
  rfl

theorem germ_single (i : Label G U x) (a : B.O x) :
    (P B U).germ x (single i a) = B.ev x a • basis B i := by
  rw [basis, ← map_smulₛₗ, Finsupp.smul_single_one]

/-- Evaluating all coefficients gives precisely the free semimodule on
the labels visible at x. -/
def coordinates (B : Scalars R G X) (U : Opens X) (x : X) :
    (P B U).fiber x →ₗ[R] (Label G U x →₀ R) :=
  desc (E := P B U) (x := x) (Finsupp.lsum R fun i =>
    { toFun := fun a => single i (B.ev x a)
      map_add' := by intros; rw [map_add, single_add]
      map_smul' := by intros; simp [Finsupp.smul_single] })

@[simp] theorem coordinates_basis (i : Label G U x) :
    coordinates B U x (basis B i) = single i 1 := by
  rw [coordinates, basis, desc_germ, Finsupp.lsum_single]
  exact congrArg (single i) (map_one (B.ev x))

def fiberEquiv (B : Scalars R G X) (U : Opens X) (x : X) :
    (P B U).fiber x ≃ₗ[R] (Label G U x →₀ R) := by
  let back := Finsupp.linearCombination R (fun i : Label G U x => basis B i)
  have left : back.comp (coordinates B U x) = LinearMap.id := by
    apply fiber_ext
    intro m
    change Stalk B U x at m
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m n hm hn => rw [map_add, map_add, map_add, hm, hn]
    | single i a =>
      rw [LinearMap.comp_apply, LinearMap.id_apply, germ_single, map_smul, map_smul,
        coordinates_basis, Finsupp.linearCombination_single, one_smul]
  have right : (coordinates B U x).comp back = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i a
    rw [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.linearCombination_single, map_smul,
      coordinates_basis, Finsupp.smul_single_one]
  exact LinearEquiv.ofLinearMap (coordinates B U x) back right left

@[simp] theorem fiberEquiv_basis (i : Label G U x) :
    fiberEquiv B U x (basis B i) = single i 1 := coordinates_basis i

theorem basis_injective (B : Scalars R G X) [Nontrivial R] (U : Opens X) (x : X) :
    Function.Injective (fun i : Label G U x => basis B i) := by
  intro i j h
  apply Finsupp.single_left_injective (one_ne_zero : (1 : R) ≠ 0)
  simpa only [coordinates_basis] using congrArg (coordinates B U x) h

end ArithmeticTensor.ESheaf.Free
