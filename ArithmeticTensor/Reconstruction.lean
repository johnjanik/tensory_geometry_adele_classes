module

public import ArithmeticTensor.Rigidity
public import Mathlib.CategoryTheory.Action
public import Mathlib.Topology.Separation.Basic

/-!
# Reconstruction from all evaluated fibers

For a group acting by homeomorphisms on a T₀ space with idempotent
coefficients, a unital linear natural isomorphism is transport by a unique
multiplier. All these isomorphisms automatically preserve bilinear pairings.
-/

@[expose] public section

open Filter Topology CategoryTheory
open TopologicalSpace Finsupp ArithmeticTensor.ESheaf.Free
noncomputable section
universe u

namespace ArithmeticTensor.ESheaf

variable {X G : Type u} [TopologicalSpace X] [Group G] [MulAction G X]
  {R : Type} [CommSemiring R] {B : Scalars R G X}
variable {x y z : X}

variable [ContinuousConstSMul G X] [Nontrivial R] [NoZeroDivisors R]
  {η : omega B x ≅ omega B y}

/-- Naturality with respect to P_U → P_X determines the label over every U. -/
theorem Unital.restrict (h : Unital η) (idem : ∀ a : R, a + a = a)
    {g k : G} (hk : component η.hom (P B ⊤) (Free.basis B (allLabel g x)) =
      Free.basis B (allLabel k y)) (U : Opens X) (hx : g⁻¹ • x ∈ U) :
    ∃ hy : k⁻¹ • y ∈ U, component η.hom (P B U) (Free.basis B (U := U) (x := x) ⟨g, hx⟩) =
      Free.basis B (U := U) (x := y) ⟨k, hy⟩ := by
  let i : Label G U x := ⟨g, hx⟩
  obtain ⟨j, hj⟩ := h.basis idem i
  have hn := natural η.hom (inclusion B U) (Free.basis B i)
  rw [inclusion_basis, hj, inclusion_basis] at hn
  have he := basis_injective B ⊤ y (hk.symm.trans hn)
  have eq : k = j.val := congrArg Subtype.val he
  subst k
  exact ⟨j.property, hj⟩

/-- Open sets detect the target of the recovered multiplier. -/
theorem Unital.target [T0Space X] (h : Unital η) (idem : ∀ a : R, a + a = a)
    {k : G} (hk : component η.hom (P B ⊤) (Free.basis B (allLabel 1 x)) =
      Free.basis B (allLabel k y)) : k • x = y := by
  apply (smul_eq_iff_eq_inv_smul k).mpr
  apply Inseparable.eq
  rw [inseparable_iff_forall_isOpen]
  intro U ho
  constructor
  · intro hx
    exact (h.restrict idem hk ⟨U, ho⟩ (by rw [inv_one, one_smul]; exact hx)).choose
  · intro hy
    have he : component η.symm.hom (P B ⊤) (Free.basis B (allLabel k y)) =
        Free.basis B (allLabel 1 x) := (atFiber η (P B ⊤)).symm_apply_eq.mpr hk.symm
    have hx := (h.symm.restrict idem he ⟨U, ho⟩ hy).choose
    rw [inv_one, one_smul] at hx
    exact hx

/-- A local representative of a germ gives a map P_U → E. Its naturality
square forces the component on that germ, even when E is not locally free. -/
theorem Unital.on_germ (h : Unital η) (idem : ∀ a : R, a + a = a)
    {k : G} (hk : component η.hom (P B ⊤) (Free.basis B (allLabel 1 x)) =
      Free.basis B (allLabel k y)) (p : k • x = y) (E : ESheaf B) (m : E.M x) :
    component η.hom E (E.germ x m) = E.germ y (E.tr k p m) := by
  obtain ⟨s, hs, rfl⟩ := E.charts.extend m
  obtain ⟨V, hv, ho, hx⟩ := mem_nhds_iff.mp (E.charts.nearby hs)
  let U : Opens X := ⟨V, ho⟩
  have hu : (1 : G)⁻¹ • x ∈ U := by rw [inv_one, one_smul]; exact hx
  obtain ⟨hy, he⟩ := h.restrict idem hk U hu
  have hsec : ∀ z ∈ U, E.charts.good s z := fun _ hz => hv hz
  let i : Label G U x := ⟨1, hu⟩
  have hn := natural η.hom (fromSection E U s hsec) (Free.basis B i)
  rw [Free.map_basis, he, Free.map_basis] at hn
  change component η.hom E (E.germ x (translate E s 1 x)) = E.germ y (translate E s k y) at hn
  rwa [translate_eq s (one_smul G x), E.tr_one, translate_eq s p] at hn

/-- The image of the identity label of P_X determines every component. -/
theorem Unital.eq_shift (h : Unital η) (idem : ∀ a : R, a + a = a)
    {k : G} (hk : component η.hom (P B ⊤) (Free.basis B (allLabel 1 x)) =
      Free.basis B (allLabel k y)) (p : k • x = y) : η = shiftIso B k p := by
  apply Iso.ext
  apply NatTrans.ext
  funext E
  apply SemimoduleCat.hom_ext
  change component η.hom E = E.transport k p
  apply fiber_ext
  intro m
  rw [transport_germ, h.on_germ idem hk p]

variable [T0Space X]

theorem Unital.exists_shift (h : Unital η) (idem : ∀ a : R, a + a = a) :
    ∃ k : G, ∃ p : k • x = y, η = shiftIso B k p := by
  obtain ⟨j, hj⟩ := h.basis idem (allLabel 1 x)
  have p := h.target idem (k := j.val) hj
  exact ⟨j.val, p, h.eq_shift idem hj p⟩

/-- For the present scalars even the unit condition alone forces tensor
compatibility on a linear natural isomorphism. -/
theorem isTensor_iff_unital (idem : ∀ a : R, a + a = a) :
    IsTensor η ↔ Unital η := by
  refine ⟨IsTensor.unit, fun h => ?_⟩
  obtain ⟨k, p, rfl⟩ := h.exists_shift idem
  exact shift_isTensor B k p

omit [T0Space X] [NoZeroDivisors R] in
theorem shift_injective {g k : G} {p : g • x = y} {q : k • x = y}
    (he : shiftIso B g p = shiftIso B k q) : g = k := by
  have ht := congrArg (fun e : omega B x ≅ omega B y =>
    component e.hom (P B ⊤) (Free.basis B (allLabel 1 x))) he
  change (P B ⊤).transport g p _ = (P B ⊤).transport k q _ at ht
  rw [transport_basis, transport_basis] at ht
  have h : g * 1 = k * 1 := congrArg Subtype.val (basis_injective B ⊤ y ht)
  exact mul_right_cancel h

/-- Page 3. The full tensor isomorphism set is the transporter from x to y. -/
def reconstruction (B : Scalars R G X)
    (idem : ∀ a : R, a + a = a) (x y : X) :
    {g : G // g • x = y} ≃ TensorIso B x y :=
  Equiv.ofBijective (fun k => ⟨shiftIso B k.val k.property, shift_isTensor B k.val k.property⟩) (by
    constructor
    · intro g k e
      exact Subtype.ext (shift_injective (congrArg Subtype.val e))
    · rintro ⟨η, h⟩
      obtain ⟨k, p, rfl⟩ := h.unit.exists_shift idem
      exact ⟨⟨k, p⟩, rfl⟩)

end ArithmeticTensor.ESheaf
