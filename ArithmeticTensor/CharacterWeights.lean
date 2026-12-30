module

public import ArithmeticTensor.ArithmeticFree

/-!
# Character weights on finite permutation orbits (page 7)

For an exponent k killing every permutation, the ordinary translation
of g^k divided by k gives the invariant character. The residual cocycle
vanishes on point stabilizers, so a choice of one origin per orbit
integrates it. No topology on the group of characters is used.
-/

@[expose] public section

open CategoryTheory Equiv Matrix
open scoped ArithmeticTensor Kronecker
noncomputable section

namespace ArithmeticTensor.FiniteFree

abbrev W (G : Type) [AddCommGroup G] := Additive D →+ G

class DivisibleWeights (G : Type) [AddCommGroup G] : Prop where
  divide (n : ℕ) (hn : 0 < n) (x : G) : ∃! y : G, n • y = x

instance : DivisibleWeights ℝ where
  divide n hn x := by
    have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [nsmul_eq_mul]
    exact ⟨x / n, mul_div_cancel₀ _ h, fun y hy => (eq_div_iff h).mpr ((mul_comm y _).trans hy)⟩

instance : DivisibleWeights TrivialGroup where
  divide _ _ _ := ⟨0, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- A finite D-set carrying one additive character per orbit. -/
structure Weighted (G : Type) [AddCommGroup G] where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  p : D →* Perm I
  w : I → W G
  inv (d : D) (i : I) : w ((p d)⁻¹ i) = w i

attribute [instance] Weighted.fin Weighted.dec

variable {G : Type} [AddCommGroup G]

theorem smul_cancel [DivisibleWeights G] {n : ℕ} (hn : 0 < n) {x y : G}
    (h : n • x = n • y) : x = y :=
  (DivisibleWeights.divide n hn _).unique h rfl

section
variable {I : Type} (p : D →* Perm I)

theorem orbit_primitive (c : D → I → G)
    (hc : ∀ d e i, c (d*e) i = c d i + c e ((p d)⁻¹ i))
    (hz : ∀ d i, (p d)⁻¹ i = i → c d i = 0) :
    ∃ b : I → G, ∀ d i, c d i = b i - b ((p d)⁻¹ i) := by
  let orbit := fun i => Set.range fun d => (p d)⁻¹ i
  have hn (i) : (orbit i).Nonempty := ⟨_, 1, rfl⟩
  have same (d : D) (i : I) : orbit ((p d)⁻¹ i) = orbit i := by
    ext j
    constructor
    · rintro ⟨e,rfl⟩
      exact ⟨d*e, by simp [Perm.mul_apply]⟩
    · rintro ⟨e,rfl⟩
      exact ⟨d⁻¹*e, by simp [Perm.mul_apply]⟩
  let base (s : Set I) (h : s.Nonempty) := h.some
  have hb (d : D) (i : I) : base _ (hn ((p d)⁻¹ i)) = base _ (hn i) := by
    exact congrArg (fun t : {s : Set I // s.Nonempty} => base t.val t.property)
      (show (⟨_,hn ((p d)⁻¹ i)⟩ : {s : Set I // s.Nonempty}) = ⟨_,hn i⟩ from
        Subtype.ext (same d i))
  have choose (i) : ∃ g, (p g)⁻¹ i = base _ (hn i) := (hn i).some_mem
  choose g hg using choose
  have unique (d e : D) (i : I) (h : (p d)⁻¹ i = (p e)⁻¹ i) : c d i = c e i := by
    have ht : (p (d * e⁻¹))⁻¹ i = i := by simp [Perm.mul_apply, h]
    have he := hc (d * e⁻¹) e i
    rwa [ht, hz _ _ ht, zero_add, inv_mul_cancel_right] at he
  refine ⟨fun i => c (g i) i, fun d i => ?_⟩
  rw [eq_sub_iff_add_eq, ← hc]
  apply unique
  simp only [map_mul, mul_inv_rev, Perm.mul_apply, hg, hb]

end

variable [LinearOrder G] [IsOrderedAddMonoid G]

namespace Weighted

omit [LinearOrder G] [IsOrderedAddMonoid G] in
theorem invariant (C : Weighted G) (d : D) (i : C.I) : C.w (C.p d i) = C.w i := by
  simpa using (C.inv d (C.p d i)).symm

def rep (C : Weighted G) : Rep D (MaxPlus G) where
  I := C.I
  A d := mono (C.p d) (fun i => valT (C.w i (.ofMul d)))
  unit d := mono_isUnit (C.p d) (fun i => unitT (C.w i (.ofMul d)))
  one := by
    rw [map_one, show Additive.ofMul (1 : D) = 0 from rfl]
    simp only [map_zero, valT_zero, mono_id]
  mul d e := by
    rw [map_mul, ofMul_mul]
    rw [show (RingHom.id (MaxPlus G) : MaxPlus G → MaxPlus G) = id from rfl, Matrix.map_id]
    simp only [mono_mul_mono, C.inv, map_add, valT_add]

end Weighted

namespace System
variable (X : Rep D (MaxPlus G))

def translation (d : D) (i : X.I) : G := logT (X.wt d i)

theorem trans_mul (d e : D) (i : X.I) :
    X.translation (d*e) i = X.translation d i + X.translation e ((X.perm d)⁻¹ i) := by
  apply valT_injective
  simp only [translation, valT_add, valT_logT]
  exact X.wt_mul d e i

theorem trans_pow (d : D) (i : X.I) (h : (X.perm d)⁻¹ i = i) (n : ℕ) :
    X.translation (d^n) i = n • X.translation d i := by
  induction n with
  | zero =>
    have e := X.trans_mul d 1 i
    rw [h, mul_one] at e
    rw [pow_zero, zero_smul]
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  | succ n ih => rw [pow_succ', trans_mul, h, ih, succ_nsmul, add_comm]

def exponent : ℕ := Nat.card (Perm X.I)

theorem exponent_pos : 0 < X.exponent := Nat.card_pos

theorem kill (d : D) : X.perm (d ^ X.exponent) = 1 := by rw [map_pow]; exact pow_card_eq_one'

variable [DivisibleWeights G]

def root (d : D) (i : X.I) : G :=
  (DivisibleWeights.divide _ X.exponent_pos (X.translation (d ^ X.exponent) i)).exists.choose

theorem root_spec (d : D) (i : X.I) :
    X.exponent • X.root d i = X.translation (d ^ X.exponent) i :=
  (DivisibleWeights.divide _ X.exponent_pos (X.translation (d ^ X.exponent) i)).exists.choose_spec

def character (i : X.I) : W G :=
  AddMonoidHom.mk' (fun g => X.root g.toMul i) fun g h => by
    apply smul_cancel X.exponent_pos
    rw [smul_add, root_spec, root_spec, root_spec, toMul_add, mul_pow,
      trans_mul, kill, inv_one, Perm.one_apply]

theorem character_inv (d : D) (i : X.I) :
    X.character ((X.perm d)⁻¹ i) = X.character i := by
  apply AddMonoidHom.ext
  intro g
  change X.root g.toMul _ = X.root g.toMul _
  apply smul_cancel X.exponent_pos
  rw [root_spec, root_spec]
  have e := X.trans_mul d (g.toMul ^ X.exponent) i
  rw [mul_comm, trans_mul, kill, inv_one, Perm.one_apply, add_comm] at e
  exact (add_left_cancel e).symm

def normal : Weighted G where
  I := X.I
  p := X.perm
  w := X.character
  inv := X.character_inv

theorem diagonal_basis : ∃ b : X.I → G, ∀ d i,
    X.translation d i - X.character i (.ofMul d) = b i - b ((X.perm d)⁻¹ i) := by
  apply orbit_primitive X.perm (fun d i => X.translation d i - X.character i (.ofMul d))
  · intro d e i
    rw [trans_mul, ofMul_mul, map_add, character_inv, add_sub_add_comm]
  · intro d i hi
    apply sub_eq_zero.mpr
    apply smul_cancel X.exponent_pos
    exact (X.trans_pow d i hi _).symm.trans (X.root_spec d i).symm

set_option backward.isDefEq.respectTransparency false in
def normalIso : X.normal.rep ≅ X := by
  let b := X.diagonal_basis.choose
  let u := monoUnit 1 (fun i => unitT (b i))
  refine isoOfInv ⟨u.val, ?_⟩ u.inv u.inv_val u.val_inv
  intro d
  change mono (1 : Perm X.I) (fun i => valT (b i)) *
      mono (X.perm d) (fun i => valT (X.character i (.ofMul d))) =
    X.A d * mono (1 : Perm X.I) (fun i => valT (b i))
  rw [X.decompose, mono_mul_mono, mono_mul_mono, one_mul, mul_one, inv_one]
  congr 1
  funext i
  rw [Perm.one_apply, ← valT_add, ← valT_logT (X.wt d i), ← valT_add]
  have e : X.translation d i - X.character i (.ofMul d) = b i - b ((X.perm d)⁻¹ i) :=
    X.diagonal_basis.choose_spec d i
  exact congrArg valT (sub_eq_sub_iff_add_eq_add.mp e).symm

end System
end ArithmeticTensor.FiniteFree
