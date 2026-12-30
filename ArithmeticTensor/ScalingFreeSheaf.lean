module

public import ArithmeticTensor.ScalingFrames

/-!
# Sheaf descent in a global frame

For a matching family on a covering sieve, undo the linearized
transition on each arrow. The resulting coordinates form matching
families for the scalar sheaf. Gluing them gives the unique solution
of the original descent problem, including on non-inclusion arrows.
-/

@[expose] public section

open CategoryTheory Matrix Opposite
open scoped ArithmeticTensor
noncomputable section

namespace ArithmeticTensor.FiniteFree.Scaling
open ScalingSite

variable {U V W : Domain} {X Y Z : ScalingFree}

namespace Descent

variable {S : Sieve U} (a : S.functor ⟶ sections X)

def piece (f : V ⟶ U) (hf : S f) : X.I → functions V :=
  a.app (op V) ⟨f,hf⟩

def untwist (f : V ⟶ U) (hf : S f) : X.I → functions V :=
  (transition_unit X f).unit.inv *ᵥ piece a f hf

theorem recover (f : V ⟶ U) (hf : S f) :
    transition X f *ᵥ untwist a f hf = piece a f hf := by
  have h : transition X f * (transition_unit X f).unit.inv = 1 :=
    (transition_unit X f).unit.val_inv
  rw [untwist, mulVec_mulVec, h, one_mulVec]

theorem compatible (f : V ⟶ U) (hf : S f) (k : W ⟶ V) :
    untwist a (k ≫ f) (S.downward_closed hf k) = pull k ∘ untwist a f hf := by
  have e : piece a (k ≫ f) (S.downward_closed hf k) = restrictVec X k (piece a f hf) :=
    a.naturality_apply k.op ⟨f,hf⟩
  apply Matrix.mulVec_injective_of_isUnit (transition_unit X (k ≫ f))
  rw [recover, e, restrictVec, transition_comp, ← mulVec_mulVec, ← recover a f hf]
  exact congrArg (transition X k).mulVec (funext fun _ => RingHom.map_mulVec _ _ _ _)

def coordinate (i : X.I) : S.functor ⟶ presheaf where
  app _ := ↾fun f => untwist a f.val f.property i
  naturality _ _ k := ConcreteCategory.hom_ext _ _ fun f =>
    congrFun (compatible a f.val f.property k.unop) i

variable (hS : S ∈ topology U)

def glue : X.I → functions U := fun i => ScalingSite.Descent.glue (coordinate a i) hS

theorem restrict (f : V ⟶ U) (hf : S f) :
    restrictVec X f (glue a hS) = piece a f hf := by
  have e : pull f ∘ glue a hS = untwist a f hf := by
    funext i
    exact congrArg (fun b : S.functor ⟶ presheaf => b.app (op V) ⟨f,hf⟩)
      (ScalingSite.Descent.glue_restrict (coordinate a i) hS)
  rw [restrictVec, e, recover]

theorem gluings : S.functorInclusion ≫ yonedaEquiv.symm
    (show (sections X).obj (op U) from glue a hS) = a := by
  apply NatTrans.ext
  funext V
  exact ConcreteCategory.hom_ext _ _ fun f => restrict a hS f.val f.property

theorem unique (b : yoneda.obj U ⟶ sections X) (hb : S.functorInclusion ≫ b = a) :
    b = yonedaEquiv.symm (show (sections X).obj (op U) from glue a hS) := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  let v : X.I → functions U := yonedaEquiv b
  have he {V : Domain} (f : V ⟶ U) (hf : S f) : pull f ∘ v = untwist a f hf := by
    apply Matrix.mulVec_injective_of_isUnit (transition_unit X f)
    rw [recover]
    change restrictVec X f v = piece a f hf
    subst a
    exact (b.naturality_apply f.op (𝟙 U)).symm.trans (congrArg (b.app (op V)) (Category.comp_id f))
  funext i
  let c := yonedaEquiv.symm (show presheaf.obj (op U) from v i)
  have hc : S.functorInclusion ≫ c = coordinate a i := by
    apply NatTrans.ext
    funext V
    exact ConcreteCategory.hom_ext _ _ fun f => congrFun (he f.val f.property) i
  have e := congrArg yonedaEquiv (ScalingSite.Descent.unique (coordinate a i) hS c hc)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
  exact e

end Descent

theorem isSheaf (X : ScalingFree) : Presheaf.IsSheaf topology (sections X) := by
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  intro U S hS
  apply Presieve.isSheafFor_iff_yonedaSheafCondition.mpr
  intro a
  exact ⟨_, Descent.gluings a hS, Descent.unique a hS⟩

def sectionsMap (f : X ⟶ Y) : sections X ⟶ sections Y where
  app U := ↾((localMaps X Y f).val U.unop).mulVec
  naturality U V k := by
    apply ConcreteCategory.hom_ext
    intro v
    change X.I → functions U.unop at v
    let B := (localMaps X Y f).val
    change B V.unop *ᵥ restrictVec X k.unop v =
      restrictVec Y k.unop (B U.unop *ᵥ v)
    have he : pull k.unop ∘ (B U.unop *ᵥ v) =
        (B U.unop).map (pull k.unop) *ᵥ (pull k.unop ∘ v) :=
      funext fun _ => RingHom.map_mulVec _ _ _ _
    unfold restrictVec
    rw [he, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (fun A => A *ᵥ (pull k.unop ∘ v)) ((localMaps X Y f).property k.unop)

/-- The underlying sheaf of sets of a globally framed finite free system. -/
def underlying : ScalingFree ⥤ ScalingSite.Sets where
  obj X := ⟨sections X, isSheaf X⟩
  map f := ObjectProperty.homMk (sectionsMap f)
  map_id X := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro v
    change X.I → functions U.unop at v
    change (1 : Matrix X.I X.I Global).map (pull (up U.unop)) *ᵥ v = v
    rw [System.map_one_mat, one_mulVec]
  map_comp {X Y Z} f g := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro v
    change X.I → functions U.unop at v
    let r := pull (up U.unop)
    change (g.mat * f.mat).map r *ᵥ v = g.mat.map r *ᵥ f.mat.map r *ᵥ v
    rw [Matrix.map_mul, mulVec_mulVec]
/-- The section maps are semilinear over pullback of functions. -/
def restrictLinear (X : ScalingFree) (f : U ⟶ V) :
    (X.I → functions V) →ₛₗ[pull f] (X.I → functions U) where
  toFun := restrictVec X f
  map_add' v w := by
    have h : pull f ∘ (v+w) = pull f ∘ v + pull f ∘ w := funext fun _ => map_add _ _ _
    rw [restrictVec, h, Matrix.mulVec_add]
    rfl
  map_smul' b v := by
    have h : pull f ∘ (b • v) = pull f b • (pull f ∘ v) := funext fun _ => map_mul _ _ _
    rw [restrictVec, h, Matrix.mulVec_smul]
    rfl

abbrev LinearMaps (X Y : ScalingFree) :=
  {g : ∀ U : Domain, (X.I → functions U) →ₗ[↥(functions U)] (Y.I → functions U) //
    ∀ {U V : Domain} (f : U ⟶ V) v, g U (restrictVec X f v) = restrictVec Y f (g V v)}

theorem compatible_iff (B : ∀ U, Matrix Y.I X.I (functions U)) :
    Compatible X Y B ↔ ∀ {U V : Domain} (f : U ⟶ V) v,
      B U *ᵥ restrictVec X f v = restrictVec Y f (B V *ᵥ v) := by
  have e {U V : Domain} (f : U ⟶ V) (v : X.I → functions V) :
      pull f ∘ (B V *ᵥ v) = (B V).map (pull f) *ᵥ (pull f ∘ v) :=
    funext fun _ => RingHom.map_mulVec _ _ _ _
  simp only [Compatible, restrictVec, e, mulVec_mulVec]
  constructor
  · intro h U V f v; rw [h f]
  · intro h U V f
    apply Matrix.ext_of_mulVec_single
    intro i
    have t : pull f ∘ (Pi.single i 1 : X.I → functions V) =
        (Pi.single i 1 : X.I → functions U) := by
      funext j
      simp [Pi.single_apply, apply_ite (pull f)]
    simpa only [t] using h f (Pi.single i 1)

/-- All sectionwise linear natural maps are induced by one global matrix. -/
def linearMaps (X Y : ScalingFree) : (X ⟶ Y) ≃ LinearMaps X Y :=
  (localMaps X Y).trans {
    toFun B := ⟨fun U => (B.val U).mulVecLin, (compatible_iff (X := X) (Y := Y) B.val).mp B.property⟩
    invFun g := ⟨fun U => (g.val U).toMatrix', (compatible_iff (X := X) (Y := Y)
      (fun U => (g.val U).toMatrix')).mpr (by
      intro U V f v
      simp only [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
      exact g.property f v)⟩
    left_inv B := Subtype.ext (funext fun _ => Matrix.toMatrix'_mulVecLin _)
    right_inv g := Subtype.ext (funext fun _ => LinearMap.mulVecLin_toMatrix' _) }

end ArithmeticTensor.FiniteFree.Scaling
