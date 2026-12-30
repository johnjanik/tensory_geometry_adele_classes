module

public import ArithmeticTensor.FiniteSystems
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Removing integral weights (page 6)

Take a power N of two acting trivially on the basis. Comparing N with
N−1 in the cocycle identity exhibits an integral primitive directly.
The same calculation works for Frobenius exponents and integral slopes.
-/

@[expose] public section

open Matrix Equiv CategoryTheory
noncomputable section

namespace ArithmeticTensor.FiniteFree

theorem kill_two {G : Type} [Group G] [Finite G] (p : ℕ+ →* G) :
    ∃ N : ℕ+, 1 < (N : ℕ) ∧ p N = 1 := by
  refine ⟨2 ^ orderOf (p 2), ?_, by rw [map_pow, pow_orderOf_eq_one]⟩
  rw [PNat.pow_coe]
  exact one_lt_pow (show 1 < ((2 : ℕ+) : ℕ) by decide) (orderOf_pos _).ne'

theorem integral_primitive {I : Type} [Fintype I] (p : ℕ+ →* Perm I)
    (a : ℕ+ → I → ℤ)
    (ha : ∀ m n i, a (m*n) i = a m i + (m : ℕ) * a n ((p m)⁻¹ i)) :
    ∃ b : I → ℤ, ∀ n i, a n i = b i - (n : ℕ) * b ((p n)⁻¹ i) := by
  classical
  obtain ⟨N, hn, hp⟩ := kill_two p
  have c (n : ℕ+) (i : I) :
      a N i + (N : ℕ) * a n i = a n i + (n : ℕ) * a N ((p n)⁻¹ i) := by
    have h := (ha N n i).symm.trans ((congrArg (fun x => a x i) (mul_comm N n)).trans (ha n N i))
    simpa only [hp, inv_one, Perm.one_apply] using h
  let L : ℕ+ := ⟨(N : ℕ) - 1, by omega⟩
  have e : ((L : ℕ) : ℤ) = (N : ℕ) - 1 := by dsimp [L]; omega
  let b := fun i => a L i - a N ((p L)⁻¹ i)
  have hN (i : I) : a N i = (1 - (N : ℕ)) * b i := by
    have h := c L i
    rw [e] at h
    dsimp [b]
    linear_combination h
  refine ⟨b, fun n i => ?_⟩
  apply Int.eq_of_mul_eq_mul_left (show ((N : ℕ) : ℤ) - 1 ≠ 0 by omega)
  have h := c n i
  rw [hN, hN] at h
  linear_combination h

/-- The two scalar calculations required by the normalization argument.
The fixed point condition concerns all scalars, including nonunits. -/
structure Split (R S : Type) [CommSemiring R] [CommSemiring S] (σ : ℕ+ → R →+* R) where
  red : R →+* S
  lift : S →+* R
  retract (a : S) : red (lift a) = a
  reduce (n : ℕ+) (x : R) : red (σ n x) = red x
  fixed (n : ℕ+) (a : S) : σ n (lift a) = lift a
  shift : ℤ → R
  zero : shift 0 = 1
  add (a b : ℤ) : shift (a+b) = shift a * shift b
  scale (n : ℕ+) (b : ℤ) : σ n (shift b) = shift ((n : ℕ) * b)
  residue (b : ℤ) : red (shift b) = 1
  factor (x : Rˣ) : ∃! b : ℤ, (x : R) = lift (red x) * shift b
  rigid (n : ℕ+) (hn : 1 < (n : ℕ)) (x : R) (u v : Sˣ)
    (h : x * lift u = lift v * σ n x) : x = lift (red x)

namespace Split

variable {R S : Type} [CommSemiring R] [CommSemiring S] {σ : ℕ+ → R →+* R}
    (d : Split R S σ)

def slope (x : Rˣ) : ℤ := (d.factor x).exists.choose

theorem factor_eq (x : Rˣ) : (x : R) = d.lift (d.red x) * d.shift (d.slope x) :=
  (d.factor x).exists.choose_spec

theorem slope_mul {x y z : Rˣ} {m : ℕ+} (h : (z : R) = x * σ m y) :
    d.slope z = d.slope x + (m : ℕ) * d.slope y := by
  refine (d.factor z).unique (d.factor_eq z) ?_
  rw [h, map_mul, d.reduce, map_mul, d.add, ← d.scale, mul_mul_mul_comm,
    ← d.factor_eq, ← d.fixed m (d.red y), ← map_mul, ← d.factor_eq]

def reduceFunctor : System ℕ+ R σ ⥤ Rep ℕ+ S :=
  System.change (MonoidHom.id _) d.red (fun n x => d.reduce n x)

def constants : Rep ℕ+ S ⥤ System ℕ+ R σ :=
  System.change (MonoidHom.id _) d.lift (fun n a => (d.fixed n a).symm)

section
variable [Nontrivial R] [NoZeroDivisors R] [Idempotent R] (X : System ℕ+ R σ)

theorem slope_cocycle (m n : ℕ+) (i : X.I) :
    d.slope (X.wt (m*n) i) =
      d.slope (X.wt m i) + (m : ℕ) * d.slope (X.wt n ((X.perm m)⁻¹ i)) :=
  d.slope_mul (X.wt_mul m n i)

def basis : X.I → ℤ :=
  (integral_primitive X.perm (fun n i => d.slope (X.wt n i)) (d.slope_cocycle X)).choose

theorem basis_spec (n : ℕ+) (i : X.I) :
    d.slope (X.wt n i) = d.basis X i - (n : ℕ) * d.basis X ((X.perm n)⁻¹ i) :=
  (integral_primitive X.perm (fun n i => d.slope (X.wt n i)) (d.slope_cocycle X)).choose_spec n i

def diag (b : X.I → ℤ) := mono (1 : Perm X.I) (fun i => d.shift (b i))

omit [Nontrivial R] [NoZeroDivisors R] [Idempotent R] in
theorem diag_mul (b : X.I → ℤ) : d.diag X b * d.diag X (-b) = 1 := by
  simp [diag, mono_mul_mono, ← d.add, d.zero]

theorem gauge_comm (n : ℕ+) :
    d.diag X (d.basis X) * ((X.A n).map d.red).map d.lift =
      X.A n * (d.diag X (d.basis X)).map (σ n) := by
  rw [X.decompose, diag, map_mono, map_mono, map_mono, mono_mul_mono, mono_mul_mono,
    one_mul, mul_one, inv_one]
  congr 1
  funext i
  simp only [Perm.one_apply, d.scale]
  rw [mul_comm]
  conv_rhs => lhs; rw [d.factor_eq, d.basis_spec]
  rw [mul_assoc, ← d.add, sub_add_cancel]

/-- The diagonal isomorphism specializes to the identity on the fiber. -/
def gauge : d.constants.obj (d.reduceFunctor.obj X) ≅ X :=
  System.isoOfInv (X := d.constants.obj (d.reduceFunctor.obj X)) (Y := X)
    ⟨d.diag X (d.basis X), d.gauge_comm X⟩ (d.diag X (-d.basis X))
    (by have h := d.diag_mul X (-d.basis X); rw [neg_neg] at h; exact h) (d.diag_mul X _)

theorem gauge_red : (d.diag X (d.basis X)).map d.red = 1 := by
  rw [diag, map_mono]
  simp only [d.residue, mono_id]

end
variable [Nontrivial S] [NoZeroDivisors S] [Idempotent S]

/-- A common power of two makes both actions diagonal. Entrywise
rigidity then applies even to singular or rectangular intertwiners. -/
theorem constant_entries {X Y : Rep ℕ+ S} (f : d.constants.obj X ⟶ d.constants.obj Y)
    (i : Y.I) (j : X.I) : f.mat i j = d.lift (d.red (f.mat i j)) := by
  obtain ⟨n, hn, h⟩ := kill_two (X.perm.prod Y.perm)
  have hx : X.perm n = 1 := congrArg Prod.fst h
  have hy : Y.perm n = 1 := congrArg Prod.snd h
  let B : Matrix Y.I X.I R := f.mat
  have e : B * (X.A n).map d.lift = (Y.A n).map d.lift * B.map (σ n) := f.comm n
  rw [X.decompose, Y.decompose, hx, hy, map_mono, map_mono] at e
  have k := congrArg (fun A : Matrix Y.I X.I R => A i j) e
  simp only [mul_mono, mono_mul, inv_one, Perm.one_apply, Matrix.map_apply] at k
  exact d.rigid n hn (B i j) (X.wt n j) (Y.wt n i) k

omit [Nontrivial S] [NoZeroDivisors S] [Idempotent S] in
theorem lift_injective : Function.Injective d.lift :=
  Function.LeftInverse.injective d.retract

instance faithful : d.constants.Faithful where
  map_injective {X Y f g} h := by
    apply System.Hom.ext
    ext i j
    exact d.lift_injective (congrArg (fun k : d.constants.obj X ⟶ d.constants.obj Y =>
      k.mat i j) h)

instance full : d.constants.Full where
  map_surjective {X Y} f := by
    let B : Matrix Y.I X.I R := f.mat
    have c (n : ℕ+) : B.map d.red * X.A n = Y.A n * B.map d.red := by
      have k : B * (X.A n).map d.lift = (Y.A n).map d.lift * B.map (σ n) := f.comm n
      have h := congrArg (fun A : Matrix Y.I X.I R => A.map d.red) k
      have e {I J : Type} (A : Matrix I J S) : (A.map d.lift).map d.red = A :=
        Matrix.ext fun _ _ => d.retract _
      have t : (B.map (σ n)).map d.red = B.map d.red :=
        Matrix.ext fun _ _ => d.reduce _ _
      simp only [Matrix.map_mul, e, t] at h
      exact h
    refine ⟨⟨B.map d.red, c⟩, System.Hom.ext ?_⟩
    exact Matrix.ext fun i j => (d.constant_entries f i j).symm

variable [Nontrivial R] [NoZeroDivisors R] [Idempotent R]

instance essSurj : d.constants.EssSurj where
  mem_essImage X := ⟨_, ⟨d.gauge X⟩⟩

instance constants_equivalence : d.constants.IsEquivalence where

def retractIso : d.constants ⋙ d.reduceFunctor ≅ 𝟭 (Rep ℕ+ S) :=
  NatIso.ofComponents (fun X =>
    System.isoOfInv (X := d.reduceFunctor.obj (d.constants.obj X)) (Y := X)
      ⟨(1 : Matrix X.I X.I S), fun n => by
        change (1 : Matrix X.I X.I S) * ((X.A n).map d.lift).map d.red =
          X.A n * (1 : Matrix X.I X.I S)
        rw [Matrix.one_mul, Matrix.mul_one]
        exact Matrix.ext fun _ _ => d.retract _⟩ (1 : Matrix X.I X.I S)
        (Matrix.one_mul _) (Matrix.one_mul _))
      (fun {X Y} f => System.Hom.ext (by
        change (1 : Matrix Y.I Y.I S) * (f.mat.map d.lift).map d.red =
          f.mat * (1 : Matrix X.I X.I S)
        rw [Matrix.one_mul, Matrix.mul_one]
        exact Matrix.ext fun _ _ => d.retract _))

instance reduction_equivalence : d.reduceFunctor.IsEquivalence := by
  let := Functor.isEquivalence_of_iso d.retractIso.symm
  exact Functor.isEquivalence_of_comp_left d.constants _

end Split
end ArithmeticTensor.FiniteFree
