module

public import ArithmeticTensor.AdeleSubgroups

/-!
# Finite adèles modulo the integral idèlic units

Use the product of unit groups of the completed local integer rings.
Even at an adèle with zero coordinates equality of subgroups is exactly
membership in one orbit.
-/

@[expose] public section

open NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section

namespace ArithmeticTensor.RationalAdele

/-- The finite integral units, indexed by nonzero primes of the integers of ℚ. -/
abbrev IntegralUnits := ∀ v : Prime, (v.adicCompletionIntegers ℚ)ˣ

def integralPart : IntegralUnits →* FinitePart where
  toFun u := ⟨fun v => (u v).val.val, Filter.Eventually.of_forall fun v => (u v).val.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem integralPart_injective : Function.Injective integralPart := by
  intro u w h
  exact funext fun v => Units.ext (Subtype.ext (congrArg (fun a : FinitePart => a v) h))

theorem size_integralPart (u : IntegralUnits) (v : Prime) : size (integralPart u) v = 1 :=
  adicCompletionIntegers.isUnit_iff_valued_eq_one.mp (u v).isUnit

private theorem local_unit (v : Prime) (x y : v.adicCompletion ℚ) (h : Valued.v x = Valued.v y) :
    ∃ u : (v.adicCompletionIntegers ℚ)ˣ, x * u.val.val = y := by
  by_cases hx : x = 0
  · rw [hx, map_zero] at h
    have hy := Valuation.zero_iff _ |>.mp h.symm
    exact ⟨1, by rw [hx, zero_mul, hy]⟩
  have hu : Valued.v (y / x) = 1 := by
    rw [map_div₀, ← h, div_self ((Valued.v.ne_zero_iff).mpr hx)]
  let z : v.adicCompletionIntegers ℚ := ⟨y / x, hu.le⟩
  have hunit : IsUnit z := adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hu
  exact ⟨hunit.unit, mul_div_cancel₀ y hx⟩

theorem subgroup_eq_iff_unit (a b : FinitePart) :
    subgroup a = subgroup b ↔ ∃ u : IntegralUnits, a * integralPart u = b := by
  rw [subgroup_eq_iff]
  constructor
  · intro h
    choose u hu using fun v => local_unit v (a v) (b v) (h v)
    exact ⟨u, FiniteAdeleRing.ext ℚ hu⟩
  · rintro ⟨u, rfl⟩ v
    rw [size_mul, size_integralPart, mul_one]

/-- Right multiplication, written as a left action in a commutative monoid. -/
@[instance_reducible] def rightAction {G M : Type*} [Group G] [CommMonoid M] (f : G →* M) : MulAction G M where
  smul u a := a * f u
  one_smul a := by change a * f 1 = a; rw [map_one, mul_one]
  mul_smul u w a := by change a * f (u * w) = a * f w * f u; rw [map_mul, mul_comm (f u), mul_assoc]

scoped instance : MulAction IntegralUnits FinitePart := rightAction integralPart

abbrev FiniteClasses := Quotient (MulAction.orbitRel IntegralUnits FinitePart)

def finiteClass (a : FinitePart) : FiniteClasses := Quotient.mk _ a

theorem finiteClass_eq (a b : FinitePart) :
    finiteClass a = finiteClass b ↔ rank a = rank b := by
  rw [eq_comm, finiteClass, finiteClass, Quotient.eq, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  change (∃ u, a * integralPart u = b) ↔ _
  rw [← subgroup_eq_iff_unit]
  refine ⟨?_, fun h => congrArg ArithmeticSite.RankGroup.carrier h⟩
  change (rank a).carrier = (rank b).carrier → rank a = rank b
  generalize rank a = A
  generalize rank b = B
  cases A
  cases B
  exact fun e => by cases e; rfl

/-- The finite quotient parametrizes embedded rational subgroups before
dividing out by positive rational homotheties. -/
def finiteEquiv : FiniteClasses ≃ ArithmeticSite.RankGroup :=
  let f : FiniteClasses → ArithmeticSite.RankGroup :=
    Quotient.lift rank fun a b h => (finiteClass_eq a b).mp (Quotient.sound h)
  Equiv.ofBijective f
    ⟨by
      intro a b
      induction a using Quotient.inductionOn with
      | _ a =>
        induction b using Quotient.inductionOn with
        | _ b => exact (finiteClass_eq a b).mpr,
     fun H => by
      obtain ⟨a, ha⟩ := rank_surjective H
      exact ⟨finiteClass a, ha⟩⟩

theorem finiteEquiv_apply (a : FinitePart) : finiteEquiv (finiteClass a) = rank a := rfl

end ArithmeticTensor.RationalAdele
