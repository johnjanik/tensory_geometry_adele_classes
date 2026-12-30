module

public import ArithmeticTensor.GroupLike

/-!
# Relabeling diagonal coalgebras

The free coalgebra on a set of labels remembers every map of sets. In particular
a coalgebra equivalence recovers a bijection, as needed on pages 3 and 5.
-/

@[expose] public section

noncomputable section

namespace ArithmeticTensor

variable {ι κ μ R : Type*} [CommSemiring R]

/-- Push a finitely supported vector along a function, summing on each fiber. -/
def relabel (R : Type*) [CommSemiring R] (f : ι → κ) :
    (ι →₀ R) →ₗc[R] (κ →₀ R) where
  toLinearMap := Finsupp.lmapDomain R R f
  counit_comp := by
    apply Finsupp.lhom_ext
    intro i r
    simp
  map_comp_comul := by
    apply Finsupp.lhom_ext
    intro i r
    simp

@[simp]
theorem relabel_single (f : ι → κ) (i : ι) (r : R) :
    relabel R f (Finsupp.single i r) = Finsupp.single (f i) r :=
  Finsupp.mapDomain_single

@[simp]
theorem relabel_id (R ι : Type*) [CommSemiring R] :
    relabel R (id : ι → ι) = CoalgHom.id R _ :=
  CoalgHom.ext fun _ => Finsupp.mapDomain_id

theorem relabel_comp (R : Type*) [CommSemiring R] (g : κ → μ) (f : ι → κ) :
    relabel R (g ∘ f) = (relabel R g).comp (relabel R f) :=
  CoalgHom.ext fun _ => Finsupp.mapDomain_comp

variable [Nontrivial R] [NoZeroDivisors R]

/-- The function on labels determined by a coalgebra map. -/
def labels (F : (ι →₀ R) →ₗc[R] (κ →₀ R)) (i : ι) : κ :=
  (basisEquivGroupLike R κ).symm
    ⟨F (Finsupp.single i 1), (isGroupLikeElem_single R i).map F⟩

theorem map_basis (F : (ι →₀ R) →ₗc[R] (κ →₀ R)) (i : ι) :
    F (Finsupp.single i 1) = Finsupp.single (labels F i) 1 :=
  congrArg GroupLike.val ((basisEquivGroupLike R κ).apply_symm_apply
    ⟨F (Finsupp.single i 1), (isGroupLikeElem_single R i).map F⟩).symm

@[simp]
theorem labels_relabel (R : Type*) [CommSemiring R] [Nontrivial R] [NoZeroDivisors R]
    (f : ι → κ) : labels (relabel R f) = f := by
  funext i
  apply Finsupp.single_left_injective (one_ne_zero (α := R))
  exact (map_basis (relabel R f) i).symm.trans (relabel_single f i 1)

@[simp]
theorem relabel_labels (F : (ι →₀ R) →ₗc[R] (κ →₀ R)) : relabel R (labels F) = F := by
  apply CoalgHom.linearMapOfClass_injective
  apply Finsupp.lhom_ext
  intro i r
  change relabel R (labels F) (Finsupp.single i r) = F (Finsupp.single i r)
  have hs : Finsupp.single i r = r • Finsupp.single i (1 : R) := by
    simp [Finsupp.smul_single]
  rw [hs, map_smul, map_smul, map_basis F, relabel_single]

/-- The set of coalgebra maps between two diagonal coalgebras is the set of
all functions between the corresponding sets of labels. -/
def relabelEquiv (R ι κ : Type*) [CommSemiring R] [Nontrivial R] [NoZeroDivisors R] :
    (ι → κ) ≃ ((ι →₀ R) →ₗc[R] (κ →₀ R)) where
  toFun := relabel R
  invFun := labels
  left_inv := labels_relabel R
  right_inv := relabel_labels

@[simp]
theorem labels_comp (F : (ι →₀ R) →ₗc[R] (κ →₀ R)) (G : (κ →₀ R) →ₗc[R] (μ →₀ R)) :
    labels (G.comp F) = labels G ∘ labels F := by
  apply (relabelEquiv R ι μ).injective
  change relabel R _ = relabel R _
  rw [relabel_labels, relabel_comp, relabel_labels, relabel_labels]

@[simp]
theorem labels_id (R ι : Type*) [CommSemiring R] [Nontrivial R] [NoZeroDivisors R] :
    labels (CoalgHom.id R (ι →₀ R)) = id := by
  rw [← relabel_id, labels_relabel]

/-- An invertible map preserving the diagonal and counit acts by a bijection
of labels, even when the two index types are infinite. -/
def labelEquiv (e : (ι →₀ R) ≃ₗc[R] (κ →₀ R)) : ι ≃ κ where
  toFun := labels e.toCoalgHom
  invFun := labels e.symm.toCoalgHom
  left_inv i := by
    have h : e.symm.toCoalgHom.comp e.toCoalgHom = CoalgHom.id R _ :=
      CoalgHom.ext (fun _ => e.symm_apply_apply _)
    exact congrFun ((labels_comp _ _).symm.trans ((congrArg labels h).trans (labels_id R ι))) i
  right_inv j := by
    have h : e.toCoalgHom.comp e.symm.toCoalgHom = CoalgHom.id R _ :=
      CoalgHom.ext (fun _ => e.apply_symm_apply _)
    exact congrFun ((labels_comp _ _).symm.trans ((congrArg labels h).trans (labels_id R κ))) j

theorem labelEquiv_basis (e : (ι →₀ R) ≃ₗc[R] (κ →₀ R)) (i : ι) :
    e (Finsupp.single i 1) = Finsupp.single (labelEquiv e i) 1 :=
  map_basis e.toCoalgHom i

end ArithmeticTensor
