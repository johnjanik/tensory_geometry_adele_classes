module

public import ArithmeticTensor.Labels

/-!
# Recovering the multiplier on the regular representation

For the regular test object on page 3, naturality for right translations
leaves exactly the left translations. Even a coalgebra endomorphism with
this property is automatically invertible.
-/

@[expose] public section

noncomputable section

namespace ArithmeticTensor

variable {R G : Type*} [CommSemiring R] [Group G]

/-- Left translation on the free semimodule with basis indexed by the group. -/
def leftShift (R : Type*) [CommSemiring R] (k : G) : (G →₀ R) →ₗc[R] (G →₀ R) :=
  relabel R (k * ·)

/-- The compatibility imposed by the right translations of basis labels. -/
def CommutesWithRight (F : (G →₀ R) →ₗc[R] (G →₀ R)) : Prop :=
  ∀ g : G, F.comp (relabel R (· * g)) = (relabel R (· * g)).comp F

@[simp]
theorem leftShift_one (R G : Type*) [CommSemiring R] [Group G] :
    leftShift R (1 : G) = CoalgHom.id R _ := by
  simp only [leftShift, one_mul]
  exact relabel_id R G

theorem leftShift_mul (R : Type*) [CommSemiring R] (g k : G) :
    leftShift R (g * k) = (leftShift R g).comp (leftShift R k) := by
  simp only [leftShift, ← relabel_comp, Function.comp_def, mul_assoc]

theorem leftShift_commutes (R : Type*) [CommSemiring R] (k : G) :
    CommutesWithRight (leftShift R k) := by
  intro g
  simp only [leftShift, ← relabel_comp, Function.comp_def, mul_assoc]

@[simp]
theorem leftShift_apply_mul (k g : G) (v : G →₀ R) :
    leftShift R k v (k * g) = v g :=
  Finsupp.mapDomain_apply_of_injective (f := (k * ·)) (fun _ _ h => mul_left_cancel h) v g

variable [Nontrivial R] [NoZeroDivisors R]

theorem leftShift_injective (R G : Type*) [CommSemiring R] [Nontrivial R]
    [NoZeroDivisors R] [Group G] : Function.Injective (leftShift R (G := G)) := by
  intro g h eq
  simpa [leftShift] using congrFun (congrArg labels eq) 1

/-- The image of the identity label determines every coefficient of the map. -/
theorem CommutesWithRight.eq_leftShift {F : (G →₀ R) →ₗc[R] (G →₀ R)}
    (h : CommutesWithRight F) : F = leftShift R (labels F 1) := by
  have hlabels : labels F = (labels F 1 * ·) := by
    funext g
    simpa using congrFun (congrArg labels (h g)) 1
  exact (relabel_labels F).symm.trans (congrArg (relabel R) hlabels)

theorem commutesWithRight_iff (F : (G →₀ R) →ₗc[R] (G →₀ R)) :
    CommutesWithRight F ↔ ∃! k : G, F = leftShift R k := by
  constructor
  · intro h
    exact ⟨_, h.eq_leftShift, fun _ hk => leftShift_injective R G (hk.symm.trans h.eq_leftShift)⟩
  · rintro ⟨k, rfl, _⟩
    exact leftShift_commutes R k

end ArithmeticTensor
