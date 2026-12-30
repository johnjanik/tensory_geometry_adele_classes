module

public import ArithmeticTensor.ArithmeticScalars

/-!
# The scalar stalk at H is H_max

The germ of the finite integer a at the positive element x has value
a • x. This respects Frobenius restrictions. Any two germs have a
common representative stage, where evaluation is injective.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ArithmeticSite

open MaxTropical Opposite
open scoped ArithmeticTensor

namespace RankGroup

variable {H K : RankGroup}

def multiples (x : H.Positive) : ℤ →+ H.carrier :=
  AddMonoidHom.mk' (fun n : ℤ => n • x.elem) (fun _ _ => add_smul _ _ _)

theorem multiples_strict (x : H.Positive) : StrictMono (multiples x) :=
  fun _ _ h => zsmul_lt_zsmul_left x.elem_pos h

def evaluate (x : H.Positive) : MaxPlus ℤ →+* MaxPlus H.carrier :=
  maxMap (multiples x) (multiples_strict x).monotone

theorem evaluate_finite (x : H.Positive) (a : ℤ) :
    evaluate x (trop (a : WithBot ℤ)) = trop (↑(a • x.elem) : WithBot H.carrier) := rfl

theorem evaluate_injective (x : H.Positive) : Function.Injective (evaluate x) :=
  trop_injective.comp ((WithBot.map_injective (multiples_strict x).injective).comp
    untrop_injective)

theorem evaluate_frobenius (x : H.Positive) (n : ℕ+) (a : MaxPlus ℤ) :
    evaluate x (frobenius n a) = evaluate (x.times n) a := by
  rcases maxCases a with rfl | ⟨k, rfl⟩
  · simp only [map_zero]
  rw [frobenius_finite, evaluate_finite, evaluate_finite, Positive.elem_times,
    mul_comm, mul_smul, natCast_zsmul]

variable (H)

/-- The map to the stalk from the stage indexed by x. -/
def stage (x : H.Positive) : MaxPlus ℤ →+* stalk H.point scalars.obj :=
  scalarGerm H.point (X := base) x

theorem stage_cases₂ (s t : stalk H.point scalars.obj) :
    ∃ (x : H.Positive) (a b : MaxPlus ℤ), H.stage x a = s ∧ H.stage x b = t :=
  scalarGerm_cases₂ H.point s t

/-- Descend the compatible maps to the filtered colimit defining the stalk. -/
def stalkValue : stalk H.point scalars.obj ⟶ MaxPlus H.carrier :=
  H.point.presheafFiberDesc (P := scalars.obj.obj)
    (fun _ x => ↾(evaluate (H := H) x)) (by
      intro X Y n x
      apply ConcreteCategory.hom_ext
      intro a
      exact evaluate_frobenius (H := H) x n a)

theorem stalkValue_germ (x : H.Positive) (a : MaxPlus ℤ) :
    H.stalkValue (H.stage x a) = evaluate x a := by
  refine (congrArg (fun t => H.stalkValue t)
    (scalarGerm_apply H.point (X := base) x a)).trans ?_
  exact ConcreteCategory.congr_hom (H.point.toPresheafFiber_presheafFiberDesc
    (P := scalars.obj.obj) (fun _ y => ↾(evaluate (H := H) y)) _ base x) a

def stalkHom : stalk H.point scalars.obj →+* MaxPlus H.carrier where
  toFun := H.stalkValue
  map_zero' := by
    obtain ⟨x⟩ := (inferInstance : Nonempty H.Positive)
    have h := H.stalkValue_germ x 0
    rwa [map_zero (H.stage x), map_zero (evaluate x)] at h
  map_one' := by
    obtain ⟨x⟩ := (inferInstance : Nonempty H.Positive)
    have h := H.stalkValue_germ x 1
    rwa [map_one (H.stage x), map_one (evaluate x)] at h
  map_add' s t := by
    obtain ⟨x, a, b, rfl, rfl⟩ := H.stage_cases₂ s t
    rw [← map_add, stalkValue_germ, stalkValue_germ, stalkValue_germ, map_add]
  map_mul' s t := by
    obtain ⟨x, a, b, rfl, rfl⟩ := H.stage_cases₂ s t
    rw [← map_mul, stalkValue_germ, stalkValue_germ, stalkValue_germ, map_mul]

theorem stalkHom_germ (x : H.Positive) (a : MaxPlus ℤ) :
    H.stalkHom (H.stage x a) = evaluate x a :=
  H.stalkValue_germ x a

theorem stalkHom_injective : Function.Injective H.stalkHom := by
  intro s t h
  obtain ⟨x, a, b, rfl, rfl⟩ := H.stage_cases₂ s t
  rw [stalkHom_germ, stalkHom_germ] at h
  rw [evaluate_injective _ h]

theorem signed_positive (y : H.carrier) : ∃ (x : H.Positive) (a : ℤ), a • x.elem = y := by
  rcases lt_trichotomy 0 y with h | h | h
  · exact ⟨⟨y, y.property, h⟩, 1, one_smul ℤ y⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty H.Positive)
    exact ⟨x, 0, (zero_smul ℤ x.elem).trans h⟩
  · refine ⟨⟨-y, (-y).property, neg_pos.mpr h⟩, -1, ?_⟩
    change (-1 : ℤ) • (-y) = y
    rw [neg_one_smul, neg_neg]

theorem stalkHom_surjective : Function.Surjective H.stalkHom := by
  intro b
  rcases maxCases b with rfl | ⟨y, rfl⟩
  · exact ⟨0, map_zero _⟩
  obtain ⟨x, a, ha⟩ := H.signed_positive y
  refine ⟨H.stage x (trop (a : WithBot ℤ)), ?_⟩
  rw [stalkHom_germ, evaluate_finite, ha]

/-- The semiring isomorphism of page 4, on the actual geometric stalk. -/
def stalkEquiv : stalk H.point scalars.obj ≃+* MaxPlus H.carrier :=
  RingEquiv.ofBijective H.stalkHom ⟨H.stalkHom_injective, H.stalkHom_surjective⟩

theorem stalkEquiv_germ (x : H.Positive) (a : MaxPlus ℤ) :
    H.stalkEquiv (H.stage x a) = evaluate x a :=
  H.stalkHom_germ x a

variable {H}

/-- The map induced on tropical semirings by an ordered embedding. -/
def Hom.onMax (f : H ⟶ K) : MaxPlus H.carrier →+* MaxPlus K.carrier :=
  maxMap f.hom f.strict.monotone

theorem Hom.onMax_finite (f : H ⟶ K) (a : H.carrier) :
    f.onMax (RankOne.finite a) = RankOne.finite (f.hom a) := rfl

theorem Hom.onMax_evaluate (f : H ⟶ K) (x : H.Positive) (a : MaxPlus ℤ) :
    f.onMax (evaluate x a) = evaluate (f.onCone x) a := by
  rcases maxCases a with rfl | ⟨n, rfl⟩
  · simp only [map_zero]
  rw [evaluate_finite, evaluate_finite]
  change RankOne.finite (f.hom (n • x.elem)) = RankOne.finite (n • f.hom x.elem)
  rw [map_zsmul]

def induced (f : H ⟶ K) : H.point.sheafFiber (A := Type) ⟶ K.point.sheafFiber :=
  (points ⋙ inverseImages).map f

theorem induced_stage (f : H ⟶ K) (x : H.Positive) (a : MaxPlus ℤ) :
    (induced f).app scalars.obj (H.stage x a) = K.stage (f.onCone x) a := by
  let g : K.point ⟶ H.point := ⟨coneMap f⟩
  exact (congrArg (fun t => (induced f).app scalars.obj t)
    (scalarGerm_apply H.point (X := base) x a)).trans
      ((change_germ g scalars.obj (X := base) x a).trans
        (scalarGerm_apply K.point (X := base) (f.onCone x) a).symm)

/-- Naturality on all ordered embeddings, including noninvertible ones. -/
theorem stalkEquiv_natural (f : H ⟶ K) (s : stalk H.point scalars.obj) :
    K.stalkEquiv ((induced f).app scalars.obj s) = f.onMax (H.stalkEquiv s) := by
  obtain ⟨x, a, _, ha, -⟩ := H.stage_cases₂ s s
  rw [← ha, induced_stage, stalkEquiv_germ, stalkEquiv_germ, Hom.onMax_evaluate]

/-- On the structure sheaf, the natural isomorphism of inverse images is u_max. -/
theorem inverseImageIso_scalars (u : H.carrier ≃+o K.carrier)
    (s : stalk H.point scalars.obj) :
    K.stalkEquiv ((inverseImageIso H K u).hom.app scalars.obj s) =
      (ofOrderIso u).hom.onMax (H.stalkEquiv s) :=
  stalkEquiv_natural (ofOrderIso u).hom s

end RankGroup
end ArithmeticTensor.ArithmeticSite
