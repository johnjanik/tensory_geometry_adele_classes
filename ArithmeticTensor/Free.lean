module

public import ArithmeticTensor.Sheaf
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Sets.Opens

/-!
# The equivariant free sheaf on translates of an open

The label g exists over x precisely if x lies in gU. Local expressions
are finite sums of labelled scalar sections. Agreement of two expressions
is open because only finitely many coefficients need to be compared.
-/

@[expose] public section

open Filter Topology CategoryTheory
open TopologicalSpace Finsupp
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf.Free

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}

abbrev Label (G : Type u) [Group G] [MulAction G X] (U : Opens X) (x : X) :=
  {g : G // g⁻¹ • x ∈ U}

abbrev Stalk (B : Scalars R G X) (U : Opens X) (x : X) := Label G U x →₀ B.O x

variable {U : Opens X} {x y z : X}

open Classical in
def atom (B : Scalars R G X) (U : Opens X) (g : G) (a : ∀ x, B.O x) (x : X) :
    Stalk B U x :=
  if h : g⁻¹ • x ∈ U then single ⟨g, h⟩ (a x) else 0

theorem atom_of_mem {g : G} (h : g⁻¹ • x ∈ U) (a : ∀ x, B.O x) :
    atom B U g a x = single ⟨g, h⟩ (a x) := by simp [atom, h]

open Classical in
def coeff (g : G) (v : Stalk B U x) : B.O x :=
  if h : g⁻¹ • x ∈ U then v ⟨g, h⟩ else 0

@[simp] theorem coeff_val (i : Label G U x) (v : Stalk B U x) :
    coeff i.val v = v i := by simp [coeff, i.property]

@[simp] theorem coeff_zero (g : G) : coeff g (0 : Stalk B U x) = 0 := by
  unfold coeff
  split <;> rfl

theorem coeff_add (g : G) (v w : Stalk B U x) :
    coeff g (v + w) = coeff g v + coeff g w := by
  unfold coeff
  split <;> simp

theorem coeff_other {g k : G} (h : k ≠ g) (a : ∀ x, B.O x) :
    coeff k (atom B U g a x) = 0 := by
  unfold atom
  split
  · unfold coeff
    split
    · exact single_eq_of_ne (fun he => h (congrArg Subtype.val he))
    · rfl
  · exact coeff_zero k

/-- Local finite expressions, saturated under equality on a neighborhood. -/
inductive Good (B : Scalars R G X) (U : Opens X) : (∀ x, Stalk B U x) → X → Prop
  | zero (x : X) : Good B U (fun _ => 0) x
  | basic (g : G) {a} {x : X} (ha : B.charts.good a x) (h : g⁻¹ • x ∈ U) :
      Good B U (atom B U g a) x
  | add {s t} {x : X} : Good B U s x → Good B U t x → Good B U (fun y => s y + t y) x
  | congr {s t} {x : X} : Good B U s x → (∀ᶠ y in 𝓝 x, s y = t y) → Good B U t x

variable [ContinuousConstSMul G X] {s t : ∀ x, Stalk B U x}

theorem mem_near {g : G} (h : g⁻¹ • x ∈ U) : ∀ᶠ y in 𝓝 x, g⁻¹ • y ∈ U :=
  (continuous_const_smul g⁻¹).continuousAt.eventually (U.isOpen.eventually_mem h)

theorem Good.nearby (hs : Good B U s x) : ∀ᶠ y in 𝓝 x, Good B U s y := by
  induction hs with
  | zero => exact Eventually.of_forall Good.zero
  | basic g ha h =>
    filter_upwards [B.charts.nearby ha, mem_near h] with y hy hm using .basic g hy hm
  | add _ _ ih it => filter_upwards [ih, it] with y hy ht using .add hy ht
  | congr _ he ih =>
    filter_upwards [ih, eventually_eventually_nhds.mpr he] with y hy ht using .congr hy ht

theorem Good.coefficients (hs : Good B U s x) (k : G) :
    B.charts.good (fun y => coeff k (s y)) x := by
  induction hs with
  | zero => simpa only [coeff_zero] using B.zero _
  | basic g ha h =>
    by_cases he : k = g
    · subst k
      apply B.charts.congr ha
      filter_upwards [mem_near h] with y hy
      rw [atom_of_mem hy]
      simp [coeff, hy]
    · exact B.charts.congr (B.zero _) (Eventually.of_forall fun _ => (coeff_other he _).symm)
  | add _ _ ih it => simpa only [coeff_add] using B.add ih it
  | congr _ he ih => exact B.charts.congr ih (he.mono fun _ h => congrArg (coeff k) h)

omit [ContinuousConstSMul G X] in
theorem Good.finite (hs : Good B U s x) :
    ∃ I : Finset G, ∀ᶠ y in 𝓝 x, ∀ k ∉ I, coeff k (s y) = 0 := by
  classical
  induction hs with
  | zero => exact ⟨∅, Eventually.of_forall fun _ k _ => coeff_zero k⟩
  | basic g ha h =>
    exact ⟨{g}, Eventually.of_forall fun _ k hk => coeff_other (by simpa using hk) _⟩
  | add _ _ ih it =>
    obtain ⟨I, hi⟩ := ih
    obtain ⟨J, hj⟩ := it
    refine ⟨I ∪ J, ?_⟩
    filter_upwards [hi, hj] with y hy hz k hk
    rw [coeff_add, hy k (fun h => hk (Finset.mem_union_left _ h)),
      hz k (fun h => hk (Finset.mem_union_right _ h)), add_zero]
  | congr _ he ih =>
    obtain ⟨I, hi⟩ := ih
    exact ⟨I, (hi.and he).mono fun _ h => h.2 ▸ h.1⟩

theorem Good.agree (hs : Good B U s x) (ht : Good B U t x) (he : s x = t x) :
    ∀ᶠ y in 𝓝 x, s y = t y := by
  classical
  obtain ⟨I, hi⟩ := hs.finite
  obtain ⟨J, hj⟩ := ht.finite
  have h : ∀ᶠ y in 𝓝 x, ∀ k ∈ I ∪ J, coeff k (s y) = coeff k (t y) :=
    (eventually_all_finset (I ∪ J)).mpr fun k _ =>
      B.charts.agree (hs.coefficients k) (ht.coefficients k) (congrArg (coeff k) he)
  filter_upwards [hi, hj, h] with y hy hz hw
  ext i
  rw [← coeff_val i, ← coeff_val i (t y)]
  by_cases hm : i.val ∈ I ∪ J
  · exact hw _ hm
  · rw [hy _ (fun h => hm (Finset.mem_union_left _ h)),
      hz _ (fun h => hm (Finset.mem_union_right _ h))]

omit [ContinuousConstSMul G X] in
theorem extend (v : Stalk B U x) : ∃ s, Good B U s x ∧ s x = v := by
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨_, .zero x, rfl⟩
  | add v w ih it =>
    obtain ⟨s, hs, rfl⟩ := ih
    obtain ⟨t, ht, rfl⟩ := it
    exact ⟨_, .add hs ht, rfl⟩
  | single i a =>
    obtain ⟨c, hc, rfl⟩ := B.charts.extend a
    exact ⟨_, .basic i.val hc i.property, atom_of_mem i.property c⟩

omit [ContinuousConstSMul G X] in
theorem Good.scale {c : ∀ x, B.O x} (hc : B.charts.good c x) (hs : Good B U s x) :
    Good B U (fun y => c y • s y) x := by
  induction hs with
  | zero => simpa using (Good.zero (B := B) (U := U) _)
  | basic g ha h =>
    apply Good.congr (.basic g (B.mul hc ha) h)
    apply Eventually.of_forall
    intro y
    unfold atom
    split <;> simp [Finsupp.smul_single]
  | add _ _ ih it => simpa only [smul_add] using (ih hc).add (it hc)
  | congr _ he ih => exact (ih hc).congr (he.mono fun y h => congrArg (c y • ·) h)

def move (g : G) (p : g • x = y) (i : Label G U x) : Label G U y :=
  ⟨g * i.val, by rw [← p, mul_inv_rev, mul_smul, inv_smul_smul]; exact i.property⟩

/-- Apply the ring map to coefficients and translate the labels. -/
def push (B : Scalars R G X) (U : Opens X) (g : G) (p : g • x = y) :
    Stalk B U x →ₛₗ[B.tr g p] Stalk B U y :=
  Finsupp.lsum (B.O y) fun i =>
    { toFun := fun a => single (move g p i) (B.tr g p a)
      map_add' := by intros; rw [map_add, single_add]
      map_smul' := by intros; simp [Finsupp.smul_single] }

omit [ContinuousConstSMul G X] in
@[simp] theorem push_single (g : G) (p : g • x = y) (i : Label G U x) (a : B.O x) :
    push B U g p (single i a) = single (move g p i) (B.tr g p a) := by
  rw [push, Finsupp.lsum_single]
  rfl

omit [ContinuousConstSMul G X] in
theorem push_one (v : Stalk B U x) : push B U 1 (one_smul G x) v = v := by
  induction v using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add _ _ ih it => rw [map_add, ih, it]
  | single i a =>
    rw [push_single, B.tr_one, show move 1 (one_smul G x) i = i from Subtype.ext (one_mul i.val)]

omit [ContinuousConstSMul G X] in
theorem push_mul (g k : G) (p : g • x = y) (q : k • y = z) (v : Stalk B U x) :
    push B U k q (push B U g p v) = push B U (k * g) (by rw [mul_smul, p, q]) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih it => rw [map_add, map_add, map_add, ih, it]
  | single i a =>
    rw [push_single, push_single, push_single, B.tr_mul]
    exact congrArg (fun j => single j _) (Subtype.ext (mul_assoc k g i.val).symm)

theorem Good.push_section (g : G) (hs : Good B U s (g⁻¹ • x)) :
    Good B U (fun y => push B U g (smul_inv_smul g y) (s (g⁻¹ • y))) x := by
  generalize hv : g⁻¹ • x = v at hs
  induction hs with
  | zero => simpa using (Good.zero (B := B) (U := U) x)
  | @basic k c v hc h =>
    subst v
    have hk : (g * k)⁻¹ • x ∈ U := by rw [mul_inv_rev, mul_smul]; exact h
    apply Good.congr (.basic (g * k) (B.tr_good g hc) hk)
    filter_upwards [mem_near hk] with y hy
    have hy' : k⁻¹ • (g⁻¹ • y) ∈ U := by rwa [mul_inv_rev, mul_smul] at hy
    rw [atom_of_mem hy, atom_of_mem hy', push_single]
    rfl
  | add _ _ ih it => simpa only [map_add] using (ih hv).add (it hv)
  | congr _ he ih =>
    apply (ih hv).congr
    rw [← hv] at he
    filter_upwards [(continuous_const_smul g⁻¹).continuousAt.eventually he] with y hy
    rw [hy]

/-- The free equivariant semimodule sheaf on the disjoint union of the translates of U. -/
abbrev P (B : Scalars R G X) (U : Opens X) : ESheaf B where
  M := Stalk B U
  charts := ⟨Good B U, Good.congr, Good.nearby, extend, Good.agree⟩
  zero := Good.zero
  add := Good.add
  scale := Good.scale
  tr g _ _ p := push B U g p
  tr_one _ := push_one
  tr_mul g k _ _ _ p q v := push_mul g k p q v
  tr_good g _ _ h := Good.push_section g h

end ArithmeticTensor.ESheaf.Free
