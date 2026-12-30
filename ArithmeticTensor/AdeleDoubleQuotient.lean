module

public import ArithmeticTensor.AdeleUnits

/-!
# The rational adèle double quotient on page 1

Take the orbit set of the commuting actions on Mathlib's full adèle ring.
The first group acts diagonally by rational multiplication, the second
by integral units at the finite places and by one at infinity.
-/

@[expose] public section

open NumberField
open scoped NumberField.AdeleRing
noncomputable section

namespace ArithmeticTensor.RationalAdele

def realEquiv := InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace

/-- The signed real coordinate of a rational adèle. -/
def arch : 𝔸[ℚ] →+* ℝ where
  toFun a := realEquiv (a.1 Rat.infinitePlace)
  map_zero' := map_zero realEquiv
  map_one' := map_one realEquiv
  map_add' _ _ := map_add realEquiv _ _
  map_mul' _ _ := map_mul realEquiv _ _

theorem arch_principal (q : ℚ) : arch (algebraMap ℚ 𝔸[ℚ] q) = (q : ℝ) :=
  eq_ratCast (arch.comp (algebraMap ℚ 𝔸[ℚ])) q

theorem ext {a b : 𝔸[ℚ]} (h : arch a = arch b) (hf : a.2 = b.2) : a = b := by
  apply Prod.ext _ hf
  funext v
  obtain rfl : v = Rat.infinitePlace := Subsingleton.elim _ _
  exact realEquiv.injective h

def assemble (t : ℝ) (a : FinitePart) : 𝔸[ℚ] :=
  ⟨fun v => (InfinitePlace.Completion.ringEquivRealOfIsReal
    (show v.IsReal by rw [Subsingleton.elim v Rat.infinitePlace]; exact Rat.isReal_infinitePlace)).symm t,
    a⟩

theorem arch_assemble (t : ℝ) (a : FinitePart) : arch (assemble t a) = t :=
  realEquiv.apply_symm_apply t

def integralIdele : IntegralUnits →* 𝔸[ℚ]ˣ :=
  MonoidHom.toHomUnits (show IntegralUnits →* 𝔸[ℚ] from
    { toFun u := (1, integralPart u)
      map_one' := rfl
      map_mul' _ _ := Prod.ext (one_mul _).symm rfl })

theorem integralIdele_injective : Function.Injective integralIdele :=
  fun _ _ h => integralPart_injective (congrArg (fun a : 𝔸[ℚ]ˣ => a.val.2) h)

theorem arch_integralIdele (u : IntegralUnits) : arch (integralIdele u) = 1 :=
  map_one realEquiv

def multiplier : ℚˣ × IntegralUnits →* 𝔸[ℚ]ˣ :=
  ((IdeleGroup.unitEmbedding (𝓞 ℚ) ℚ).comp (MonoidHom.fst _ _)) *
    (integralIdele.comp (MonoidHom.snd _ _))

scoped instance : MulAction (ℚˣ × IntegralUnits) 𝔸[ℚ] :=
  MulAction.compHom 𝔸[ℚ] multiplier

theorem action_eq (a : 𝔸[ℚ]) (k : ℚˣ) (u : IntegralUnits) :
    (k, u) • a = k • a * (integralIdele u : 𝔸[ℚ]) := by
  rw [Units.smul_def, Algebra.smul_def]
  exact mul_right_comm (algebraMap ℚ 𝔸[ℚ] k.val) (integralIdele u : 𝔸[ℚ]) a

/-- The set ℚˣ ∖ 𝔸[ℚ] / Ẑˣ, including all noninvertible adèles. -/
abbrev DoubleQuotient := Quotient (MulAction.orbitRel (ℚˣ × IntegralUnits) 𝔸[ℚ])

def doubleClass (a : 𝔸[ℚ]) : DoubleQuotient := Quotient.mk _ a

theorem doubleClass_eq (a b : 𝔸[ℚ]) :
    doubleClass a = doubleClass b ↔
      ∃ (k : ℚˣ) (u : IntegralUnits), k • a * (integralIdele u : 𝔸[ℚ]) = b := by
  rw [eq_comm, doubleClass, doubleClass, Quotient.eq, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  exact ⟨fun ⟨⟨k,u⟩, h⟩ => ⟨k, u, (action_eq _ _ _).symm.trans h⟩,
    fun ⟨k, u, h⟩ => ⟨(k,u), (action_eq _ _ _).trans h⟩⟩

theorem subgroup_principal (a : FinitePart) (k q : ℚ) :
    q ∈ subgroup (algebraMap ℚ FinitePart k * a) ↔ k * q ∈ subgroup a := by
  simp only [mem_subgroup, size_mul, size_principal, map_mul, mul_assoc]
  exact forall_congr' fun v => by rw [mul_left_comm]

private theorem signed_criterion (a b : 𝔸[ℚ]) :
    doubleClass a = doubleClass b ↔ ∃ k : ℚˣ, arch b = (k.val : ℝ) * arch a ∧
      ∀ q : ℚ, q ∈ subgroup b.2 ↔ k.val * q ∈ subgroup a.2 := by
  rw [doubleClass_eq]
  apply exists_congr
  intro k
  have real (u : IntegralUnits) :
      arch (k • a * (integralIdele u : 𝔸[ℚ])) = (k.val : ℝ) * arch a := by
    rw [Units.smul_def, Algebra.smul_def, map_mul, map_mul, arch_integralIdele,
      mul_one, arch_principal]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨real u, fun q => by
      have h := (subgroup_eq_iff_unit (algebraMap ℚ FinitePart k.val * a.2)
        (k • a * (integralIdele u : 𝔸[ℚ])).2).mpr ⟨u, rfl⟩
      rw [← h, subgroup_principal]⟩
  · rintro ⟨h, hf⟩
    have he : subgroup (algebraMap ℚ FinitePart k.val * a.2) = subgroup b.2 :=
      AddSubgroup.ext fun q => (subgroup_principal a.2 k.val q).trans (hf q).symm
    obtain ⟨u, hu⟩ := (subgroup_eq_iff_unit _ _).mp he
    exact ⟨u, ext ((real u).trans h.symm) hu⟩

/-- Absorb the sign of the rational multiplier in the finite integral units.
The same positive ratio acts on both the subgroup and the real coordinate. -/
theorem criterion (a b : 𝔸[ℚ]) :
    doubleClass a = doubleClass b ↔ ∃ r : ℚ, 0 < r ∧ |arch b| = (r : ℝ) * |arch a| ∧
      ∀ q : ℚ, q ∈ subgroup b.2 ↔ r * q ∈ subgroup a.2 := by
  rw [signed_criterion]
  constructor
  · rintro ⟨k, h, hf⟩
    refine ⟨|k.val|, abs_pos.mpr k.ne_zero, by rw [h, abs_mul, Rat.cast_abs], fun q => ?_⟩
    rcases le_total 0 k.val with hk | hk
    · rw [abs_of_nonneg hk]; exact hf q
    · rw [abs_of_nonpos hk, neg_mul, AddSubgroup.neg_mem_iff]; exact hf q
  · rintro ⟨r, hr, h, hf⟩
    have e : |arch b| = |(r : ℝ) * arch a| := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < r from Rat.cast_pos.mpr hr)]
      exact h
    rcases abs_eq_abs.mp e with he | he
    · exact ⟨Units.mk0 r hr.ne', he, hf⟩
    · refine ⟨Units.mk0 (-r) (neg_ne_zero.mpr hr.ne'), ?_, fun q => ?_⟩
      · change arch b = ((-r : ℚ) : ℝ) * arch a
        rw [Rat.cast_neg, neg_mul, he]
      · change _ ↔ -r * q ∈ subgroup a.2
        rw [neg_mul, AddSubgroup.neg_mem_iff]
        exact hf q

end ArithmeticTensor.RationalAdele
