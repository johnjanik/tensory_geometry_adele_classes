module

public import ArithmeticTensor.ScalingSite

/-!
# Recovering the location of an element of a Scaling Site point

Restrict to the half-line to obtain a flat arithmetic action. Every local
fiber injects into that action. For each global element the opens carrying
it form a completely prime filter, hence the neighborhoods of a unique
point of the Hausdorff half-line. This location commutes with dilations.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace ArithmeticTensor.ScalingSite

open ArithmeticSite (act Flat base)

variable (p : SitePoint) {U V W : Domain}

abbrev total := dilations ⋙ p.fiber

abbrev push (U : Domain) := p.fiber.map (up U)

theorem push_map (f : U ⟶ V) (x : p.fiber.obj U) :
    push p V (p.fiber.map f x) = act (total p) f.n (push p U x) := by
  change p.fiber.map (up V) (p.fiber.map f x) = p.fiber.map (scale f.n) (p.fiber.map (up U) x)
  rw [← Functor.map_comp_apply, factor, Functor.map_comp_apply]

theorem push_whole (x : p.fiber.obj whole) : push p whole x = x := by
  have e : up whole = 𝟙 whole := Hom.ext rfl
  rw [push, e, p.fiber.map_id, types_id_apply]

theorem push_to_whole (f : U ⟶ whole) (x : p.fiber.obj U) :
    act (total p) f.n (push p U x) = p.fiber.map f x :=
  (push_map p f x).symm.trans (push_whole p _)

theorem total_flat : Flat (total p) where
  inhabited := by
    obtain ⟨@⟨U, x⟩⟩ := IsCofiltered.nonempty (C := p.fiber.Elements)
    exact ⟨push p U x⟩
  common x y := by
    obtain ⟨@⟨U, z⟩, f, g, -⟩ := IsCofilteredOrEmpty.cone_objs
      (p.fiber.elementsMk whole x) (p.fiber.elementsMk whole y)
    exact ⟨push p U z, f.hom.n, g.hom.n, (push_to_whole p f.hom z).trans f.map_val,
      (push_to_whole p g.hom z).trans g.map_val⟩
  free x m n h := by
    let X := p.fiber.elementsMk whole x
    let Y := p.fiber.elementsMk whole (act (total p) n x)
    let f : X ⟶ Y := Functor.Elements.homMk (scale m) h
    let g : X ⟶ Y := Functor.Elements.homMk (scale n) rfl
    obtain ⟨W, k, hk⟩ := IsCofilteredOrEmpty.cone_maps f g
    exact mul_right_cancel (show m * k.hom.n = n * k.hom.n from
      congrArg (fun e : W ⟶ Y => e.hom.n) hk)

theorem common_lift {x : p.fiber.obj U} {y : p.fiber.obj V} (e : push p U x = push p V y) :
    ∃ (W : Domain) (z : p.fiber.obj W) (f : W ⟶ U) (g : W ⟶ V),
      p.fiber.map f z = x ∧ p.fiber.map g z = y ∧ f.n = g.n := by
  obtain ⟨@⟨W, z⟩, f, g, -⟩ := IsCofilteredOrEmpty.cone_objs
    (p.fiber.elementsMk U x) (p.fiber.elementsMk V y)
  refine ⟨W, z, f.hom, g.hom, f.map_val, g.map_val, (total_flat p).free (push p W z) ?_⟩
  rw [← push_map, ← push_map, f.map_val, g.map_val]
  exact e

theorem push_injective (U : Domain) : Function.Injective (push p U) := by
  intro x y e
  obtain ⟨W, z, f, g, rfl, rfl, h⟩ := common_lift p e
  rw [show f = g from Hom.ext h]

variable (x : p.fiber.obj whole)

def Lives (U : Domain) : Prop := ∃ y, push p U y = x

theorem lives_whole : Lives p x whole := ⟨x, push_whole p _⟩

theorem lives_meet (hu : Lives p x U) (hv : Lives p x V) : Lives p x (meet U V) := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, e⟩ := hv
  obtain ⟨W, z, f, g, rfl, rfl, h⟩ := common_lift p e.symm
  let k : W ⟶ meet U V := ⟨f.n, fun t ht => ⟨f.maps t ht, by rw [h]; exact g.maps t ht⟩⟩
  exact ⟨p.fiber.map k z, (push_map p k z).trans (push_map p f z).symm⟩

/-- A lift over an open also lifts over some member of any open cover. -/
theorem lives_cover (hu : Lives p x U) (P : Domain → Prop)
    (cover : ∀ t ∈ U.opens, ∃ V : Domain, P V ∧ t ∈ V.opens) :
    ∃ V, P V ∧ Lives p x V := by
  let S : Sieve U :=
    { arrows := fun {W} f => ∃ (V : Domain) (g : W ⟶ V), P V ∧ g.n = f.n
      downward_closed := by
        rintro W D f ⟨V, g, h, he⟩ k
        exact ⟨V, k ≫ g, h, by simp only [comp_n, he]⟩ }
  have hs : S ∈ topology U := by
    intro t ht
    obtain ⟨V, hv, h⟩ := cover t ht
    exact ⟨meet U V, inc inf_le_left, ⟨V, inc inf_le_right, hv, rfl⟩, rfl, ht, h⟩
  obtain ⟨y, rfl⟩ := hu
  obtain ⟨W, f, ⟨V, g, hv, e⟩, z, rfl⟩ := p.jointly_surjective S hs y
  exact ⟨V, hv, p.fiber.map g z, by rw [push_map, push_map, e]⟩

theorem lives_nonempty (hu : Lives p x U) : ∃ t, t ∈ U.opens := by
  by_contra h
  obtain ⟨_, hf, -⟩ := lives_cover p x hu (fun _ => False)
    (fun t ht => (h ⟨t, ht⟩).elim)
  exact hf

/-- An element cannot be omitted locally everywhere. Hausdorff separation
then excludes any extra open from the filter. -/
theorem exists_location : ∃ t : Ray, ∀ U : Domain, Lives p x U ↔ t ∈ U.opens := by
  have h : ∃ t : Ray, ∀ U : Domain, t ∈ U.opens → Lives p x U := by
    by_contra! hn
    obtain ⟨V, hV, hv⟩ := lives_cover p x (lives_whole p x) (fun V => ¬ Lives p x V)
      (fun t _ => by obtain ⟨V, ht, hV⟩ := hn t; exact ⟨V, hV, ht⟩)
    exact hV hv
  obtain ⟨t, ht⟩ := h
  refine ⟨t, fun U => ⟨fun hu => ?_, ht U⟩⟩
  by_contra hn
  let P (V : Domain) := ∃ W : Domain, t ∈ W.opens ∧
    ∀ z, z ∈ V.opens → z ∉ W.opens
  have hc (y : Ray) (hy : y ∈ U.opens) : ∃ V : Domain, P V ∧ y ∈ V.opens := by
    obtain ⟨v, w, hv, hw, hyv, htw, hd⟩ :=
      t2_separation (show y ≠ t from fun e => hn (e ▸ hy))
    exact ⟨⟨⟨v, hv⟩⟩, ⟨⟨⟨w, hw⟩⟩, htw, fun _ hz => Set.disjoint_left.mp hd hz⟩, hyv⟩
  obtain ⟨V, ⟨W, hw, hd⟩, hv⟩ := lives_cover p x hu P hc
  obtain ⟨z, hz⟩ := lives_nonempty p x (lives_meet p x hv (ht W hw))
  exact hd z hz.1 hz.2

def location : Ray := (exists_location p x).choose

theorem lives_iff (U : Domain) : Lives p x U ↔ location p x ∈ U.opens :=
  (exists_location p x).choose_spec U

theorem location_ext {s t : Ray} (h : ∀ U : Domain, s ∈ U.opens → t ∈ U.opens) : s = t := by
  by_contra hn
  exact (h ⟨⟨{t}ᶜ, isClosed_singleton.isOpen_compl⟩⟩ hn) rfl

theorem location_act (n : ℕ+) :
    location p (act (total p) n x) = dil n (location p x) := by
  symm
  apply location_ext
  intro U ht
  obtain ⟨a, ha⟩ := (lives_iff p x (pre n U)).mpr ht
  let f : pre n U ⟶ U := ⟨n, fun _ h => h⟩
  exact (lives_iff p _ U).mp ⟨p.fiber.map f a, by rw [push_map, ha]⟩

theorem location_natural {q : SitePoint} (η : p.fiber ⟶ q.fiber) :
    location p x = location q (η.app whole x) := by
  apply location_ext
  intro U ht
  obtain ⟨a, rfl⟩ := (lives_iff p x U).mpr ht
  exact (lives_iff q _ U).mp ⟨η.app U a, (η.naturality_apply (up U) a).symm⟩

end ArithmeticTensor.ScalingSite
