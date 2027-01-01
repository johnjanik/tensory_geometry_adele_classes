# Lean work plan for Tensor geometry of adèle classes

The [manuscript](adele-class-tensor-geometry.pdf) uses two different sizes of
representation category. Pages 3 and 5 use free objects on arbitrary sets.
Pages 6 and 7 restrict to finite free objects. The formalization must keep
these hypotheses separate.

## What Lean checks

### Tropical points and the rational adèle double quotient on page 1

The page 1 bijections are implemented on isomorphism classes using
Mathlib's `CategoryTheory.Skeleton`. All three maps are in
`ArithmeticTensor.RationalAdele`. The first two go from a double class to
the class of its associated point. Their inverses give the direction
from points to adèles.

```lean
import ArithmeticTensor

open ArithmeticTensor ArithmeticTensor.RationalAdele CategoryTheory

noncomputable example :
    Skeleton (Topos.Point ArithmeticSite.scalars TropicalReal) ≃ DoubleQuotient :=
  arithmeticEquiv.symm

noncomputable example : Skeleton ScalingSite.Valued ≃ DoubleQuotient :=
  scalingEquiv.symm

noncomputable example : Skeleton ArithmeticPoint ≃ Skeleton ScalingSite.Valued :=
  pointClasses
```

Write $a=(a_\infty,a_f)\in\mathbb A_{\mathbb Q}$. The subgroup and the
character on its finite tropical elements are

$$
H(a_f)=\{q\in\mathbb Q\mid q a_v\in\mathcal O_v
                   \text{ for every finite }v\},\qquad
\chi_a(q)=\lvert a_\infty\rvert q.
$$

The character also sends minus infinity to minus infinity. A zero finite
coordinate imposes no bound at that prime. The character factors through
the Booleans precisely when $a_\infty=0$.

1. [AdeleDenominators.lean](ArithmeticTensor/AdeleDenominators.lean)
   proves that $H(a_f)$ is nonzero. Given one permissible valuation at a
   chosen prime, `exists_at` realizes it by clearing the finitely many
   other denominators with an integer that is a unit at the chosen prime.
   Thus $H(a_f)$ determines all the finite valuations.
2. [AdeleSubgroups.lean](ArithmeticTensor/AdeleSubgroups.lean) constructs
   a finite adèle for every nonzero additive subgroup $H\subseteq\mathbb Q$.
   For each prime, the set of valuation exponents of nonzero elements of
   $H$ either has a largest element or is unbounded above. In the latter
   case the coordinate is zero. One nonzero element of $H$ ensures the
   resulting family belongs to the restricted product. The ideal of
   integer multipliers taking $q$ into $H$ proves the local-to-global
   membership test `local_global`.
3. [AdeleUnits.lean](ArithmeticTensor/AdeleUnits.lean) proves `finiteEquiv`,
   identifying the finite adèles modulo $\prod_v\mathcal O_v^\times$
   with the embedded rational subgroups. Equal local values give a unit
   ratio on nonzero coordinates. At two zero coordinates the unit one works.
4. [AdeleDoubleQuotient.lean](ArithmeticTensor/AdeleDoubleQuotient.lean)
   defines `DoubleQuotient` on Mathlib's full `𝔸[ℚ]` by the commuting
   actions of $\mathbb Q^\times$ and $\widehat{\mathbb Z}^{\,\times}$.
   The integral units have real component one. The sign of the rational
   multiplier can be absorbed at the finite places. Two representatives
   $a,b$ have the same class exactly when some $r\in\mathbb Q_{>0}$
   satisfies $H(a_f)=rH(b_f)$ and
   $\lvert b_\infty\rvert=r\lvert a_\infty\rvert$.
5. [ArithmeticWeights.lean](ArithmeticTensor/ArithmeticWeights.lean)
   proves every tropical character on $H_{\max}$ has a unique nonnegative
   real weight in the chosen rational coordinates. Ordered isomorphisms
   between subgroups are positive rational homotheties.
   [ArithmeticAdele.lean](ArithmeticTensor/ArithmeticAdele.lean) matches the
   character equation to the double-class criterion and uses
   `ArithmeticSite.Valued.classification` to cover arbitrary tropical points.
6. [ScalingAdele.lean](ArithmeticTensor/ScalingAdele.lean) uses the
   character on finite elements as the location map of a Scaling Site
   cone. `ArithmeticSite.Valued.toScaling` compares the point groupoids
   with the tropical base fixed on the Scaling Site. `pointClasses_apply`
   identifies the classes of the two points attached to any given adèle.

[AdeleComparison.lean](ArithmeticTensor/AdeleComparison.lean) checks the
zero adèle, giving $\mathbb Q$ and the Boolean character, and the unit
adèle, giving $\mathbb Z$ and the inclusion character. The finite sign
idèle with real component $1$ and all finite components $-1$ gives the
same point class as $1$ on both sites. Their full adèle fiber functors
on page 3 admit no tensor isomorphism. The comparison on page 1 concerns
points and does not assert an equivalence of representation categories.

### General reconstruction on page 5

Let $C$ be the underlying category of a topos and $\mathcal O$ an internal
commutative semiring. Write $p=(P,\chi)$ and $q=(Q,\psi)$ for two points
with characters into the real max-plus semiring $\mathbb T$. On all
internal $\mathcal O$-semimodules set
$\omega_p(M)=\mathbb T\otimes_{P\mathcal O}P M$. Lean proves

$$
\operatorname{Iso}^{\otimes}(\omega_p,\omega_q)
\simeq \{\alpha:P\xrightarrow{\sim}Q\mid
  \forall a\in P\mathcal O,\ \psi(\alpha_{\mathcal O}(a))=\chi(a)\}.
$$

The isomorphism on the right is natural on **every object of $C$**.
[ToposReconstruction](ArithmeticTensor/ToposReconstruction.lean) gives
the following entry point for Mathlib sites. The site can have any
Grothendieck topology.

```lean
import ArithmeticTensor

open CategoryTheory ArithmeticTensor ArithmeticTensor.Topos
open scoped ArithmeticTensor

noncomputable example {D : Type} [Category.{0} D] {J : GrothendieckTopology D}
    (O : Scalars (Sheaf J (Type))) (p q : GrothendieckTopology.Point.{0} J)
    (χ : (p.sheafFiber (A := Type)).obj O.obj →+* TropicalReal)
    (ψ : (q.sheafFiber (A := Type)).obj O.obj →+* TropicalReal) :
    (sitePoint O p χ).TensorIso (sitePoint O q ψ) ≃
      {α : p.sheafFiber (A := Type) ≅ q.sheafFiber // ∀ a, ψ (α.hom.app O.obj a) = χ a} :=
  tropicalSiteReconstruction O p q χ ψ
```

The abstract result `Point.reconstruction` needs only finite limits in
$C$ and left exact left adjoints $P,Q:C\to\mathrm{Set}$. No hypothesis
about enough points occurs. It works with a nontrivial commutative
coefficient semiring $R$ with idempotent addition and no zero divisors.
These conditions concern $R$ alone. The hom-sets of $C$, the sets at a
point and $R$ share one universe. The objects of $C$ can be larger.

#### How the comparison is proved

1. [PointOps](ArithmeticTensor/PointOps.lean) encodes internal algebra
   by generalized elements. For every test object $U$, the sections
   $C(U,\mathcal O)$ form a commutative semiring, and $C(U,M)$ is a
   semimodule over it. The operations commute with restriction. By Yoneda
   this describes internal operations. Finite products let us evaluate
   several elements using one common test object. [PointFiber](ArithmeticTensor/PointFiber.lean)
   constructs the functor and proves that images of germs span.
2. The proof uses the point adjunction to carry out the manuscript's
   free-generator argument on sets. [PointDirectImage](ArithmeticTensor/PointDirectImage.lean)
   constructs $q_*V$ with sections $C(U,q_*V)\simeq (QU\to V)$ and
   pointwise scalar action through $\psi$. Transposing a linear map
   $\omega_q(M)\to V$ gives an internal linear map $M\to q_*V$.
3. [PointProbe](ArithmeticTensor/PointProbe.lean) turns a natural
   transformation $\eta:\omega_p\to\omega_q$ into operations
   $(QX\to V)\to(PX\to V)$ for all $X,V$. They commute with precomposition,
   linear postcomposition and composition of transformations.
   [PointRecover](ArithmeticTensor/PointRecover.lean) tests on the function
   taking each label to its basis vector. Invertibility and preservation
   of the unit let [FreeRigidity](ArithmeticTensor/FreeRigidity.lean)
   recover a single label. Every function test at $t$ is evaluation at
   that label $\alpha_X(t)$. Testing on $\psi$ proves the scalar equation.
4. [PointShift](ArithmeticTensor/PointShift.lean) proves both inverse laws.
   The map of fibers sends $c\otimes m$ to $c\otimes\alpha_M(m)$.
   [PointPairing](ArithmeticTensor/PointPairing.lean) proves compatibility
   with all internal bilinear maps. In fact unitality suffices for a
   natural **isomorphism** here. [PointGroupoid](ArithmeticTensor/PointGroupoid.lean)
   proves the groupoid equivalence, including composition, for the family
   of fibers indexed by the valued points.

#### Tensor products and Mathlib

`Point.TensorIso` uses the unit and all internal bilinear maps, so the
theorem requires no global choice of tensor products. [PointTensor](ArithmeticTensor/PointTensor.lean)
proves that any internal tensor product given by a universal bilinear map
evaluates to the tensor product of the two fibers. It proves the equivalence
with the usual comparison squares when tensor products exist.
[PointMonoidal](ArithmeticTensor/PointMonoidal.lean) takes a chosen monoidal
structure on internal semimodules and a `TensorPresentation` specifying
the universal maps and the action of the structural morphisms on pure
tensors. It constructs the strong monoidal structure on each fiber, proves
preservation of a compatible braiding, and gives `Point.monoidalReconstruction`
with `NatTrans.IsMonoidal`. Constructing a global internal tensor product
by sheafification on an arbitrary site is separate from the intrinsic theorem.

### Geometric points of the Arithmetic Site on pages 4–5

[ArithmeticRankOne](ArithmeticTensor/ArithmeticRankOne.lean) proves the
classification as an equivalence of categories. An `OrderedRankOne` is a
nonzero linearly ordered abelian group in which, for any $x$ and nonzero
$u$, there are integers $n\ne0$ and $m$ with $nx=mu$. Its morphisms are
strictly increasing additive homomorphisms. Lean constructs the rational
embedding $x\mapsto m/n$ after choosing $u>0$.

The site is `SingleObj ℕ+` with the bottom Grothendieck topology. Its
sheaves of sets are presheaves. The two statements below keep track of
the variance. Natural transformations of inverse images go in the same
direction as ordered embeddings. Mathlib's site point arrows follow
SGA and go in the opposite direction.

```lean
import ArithmeticTensor

open CategoryTheory ArithmeticTensor ArithmeticTensor.ArithmeticSite
open scoped ArithmeticTensor

noncomputable example : Geometric.InverseImage ≌ OrderedRankOne :=
  OrderedRankOne.classification

noncomputable example : SitePointᵒᵖ ≌ OrderedRankOne :=
  OrderedRankOne.siteClassification

noncomputable example (H K : RankGroup) :
    (H.carrier ≃+o K.carrier) ≃
      (H.point.sheafFiber (A := Type) ≅ K.point.sheafFiber) :=
  inverseImageIso H K
```

The rational model `RankGroup` remembers a nonzero subgroup of
$\mathbb Q$. The choice of embedding is forgotten by an equivalence.

1. [ArithmeticFlat](ArithmeticTensor/ArithmeticFlat.lean) characterizes
   cofilteredness of the category of elements. The set is inhabited,
   every pair has a common predecessor, and $mx=nx$ implies $m=n$.
2. [ArithmeticCone](ArithmeticTensor/ArithmeticCone.lean) constructs the
   flat action on $H_{>0}$. For $x/y=m/n$ in lowest terms, Bézout gives
   $x/m=y/n\in H$. Conversely, [ArithmeticCoordinates](ArithmeticTensor/ArithmeticCoordinates.lean)
   chooses one element $u$ of a flat action and gives $x$ coordinate $m/n$
   when $nx=mu$. Integer multiples of these coordinates form a subgroup
   with exactly the prescribed positive cone.
3. [ArithmeticMorphisms](ArithmeticTensor/ArithmeticMorphisms.lean) shows
   that every equivariant map has a single positive rational ratio and
   extends uniquely to an ordered embedding. [ArithmeticPoints](ArithmeticTensor/ArithmeticPoints.lean)
   proves the site equivalence, including noninvertible morphisms.
4. [ArithmeticInverseImage](ArithmeticTensor/ArithmeticInverseImage.lean)
   proves full faithfulness on all sheaves using the representable.
   [ArithmeticGeometric](ArithmeticTensor/ArithmeticGeometric.lean) starts
   from an arbitrary left exact left adjoint to sets. The right adjoint
   shows that sections represent every element. Preserved products
   give common predecessors, and preserved equalizers give refinements
   of equal images. The comparison with the resulting site fiber is a
   natural isomorphism.

#### The scalar stalk and valued points

[ArithmeticScalars](ArithmeticTensor/ArithmeticScalars.lean) constructs
$\mathbb Z_{\max}$ with the Frobenius action as an internal commutative
semiring. [ArithmeticStalk](ArithmeticTensor/ArithmeticStalk.lean) proves
`RankGroup.stalkEquiv`. A finite integer $a$ at $x\in H_{>0}$ gives
$ax$ in $H_{\max}$, and minus infinity maps to minus infinity. The map
respects restrictions and is natural for every ordered embedding.

[ArithmeticValued](ArithmeticTensor/ArithmeticValued.lean) proves that
every tropical-valued point is represented by a pair $(H,\chi)$ with
$\chi:H_{\max}\to\mathbb T$. For such pairs `Valued.reconstruction` gives

```lean
noncomputable example (x y : Valued) :
    x.point.TensorIso y.point ≃
      {u : x.H.carrier ≃+o y.H.carrier //
        ∀ a, y.χ ((RankGroup.ofOrderIso u).hom.onMax a) = x.χ a} :=
  x.reconstruction y
```

`Valued.fiberEquivalence` upgrades the result to a groupoid equivalence.
It uses the intrinsic definition of tensor arrows from the general
reconstruction above.

#### Arithmetic Site stabilizers on page 5

[RationalStabilizer](ArithmeticTensor/RationalStabilizer.lean) starts with a
nonzero additive subgroup $H\subseteq\mathbb Q$ and a semiring character
$\chi:H_{\max}\to\mathbb T$. The theorem `RankOne.classification` computes
the group of order-preserving additive automorphisms of $H$ that fix $\chi$.

* If the restriction of $\chi$ to finite scalars is injective, the
  stabilizer is trivial.
* Otherwise every finite scalar maps to the tropical unit. Multiplication
  induces an isomorphism from $\{r\in\mathbb Q^\times\mid r>0,\ rH=H\}$
  to the stabilizer. `RankOne.booleanStabilizer_apply` gives its action.

The proof clears the denominator of $x/u$ for any nonzero $u\in H$.
Thus an additive map to a torsion-free abelian group is determined by its
value at $u$. The file also constructs the Boolean and inclusion characters.
[ArithmeticReconstruction](ArithmeticTensor/ArithmeticReconstruction.lean)
transports this calculation to the automorphism group of the evaluated
fiber functor. `Valued.tensorAut_cases` gives the two alternatives.
[ArithmeticPrime](ArithmeticTensor/ArithmeticPrime.lean) treats
$H=\mathbb Z[1/p]$ for a prime $p$. It shows that the multiplier and its
reciprocal have numerators whose product is a power of $p$. Thus the
positive scales are precisely $p^k$ for a unique $k\in\mathbb Z$.
`Prime.booleanAut` gives the group isomorphism from the exponents,
`Prime.booleanAut_scale` checks the multiplier, and `Prime.inclusionAut`
proves triviality for the inclusion character.

### Geometric points of the Scaling Site on pages 4–5

[ScalingGeometric](ArithmeticTensor/ScalingGeometric.lean) proves an equivalence
between **all** geometric inverse images and a disjoint sum of categories.
The two summands distinguish what happens to the embedding of the group.

| Support | Data | Value on an open $U$ | Maps of inverse images |
| --- | --- | --- | --- |
| Zero | Abstract ordered rank-one group $H$ | $H_{>0}$ if $0\in U$, empty otherwise | Strictly increasing additive homomorphisms |
| Positive | Nonzero rank-one subgroup $S\subseteq\mathbb R$ | $U\cap S\cap(0,\infty)$ | The single inclusion when $S\subseteq T$, none otherwise |

There are no morphisms between the summands in either direction.
The positive points are isomorphic exactly when the actual subgroups
coincide, and their automorphisms are trivial. At zero, composition
of point automorphisms agrees with composition of order automorphisms.

```lean
import ArithmeticTensor

open CategoryTheory ArithmeticTensor ArithmeticTensor.ScalingSite
open ArithmeticTensor.ArithmeticSite (OrderedRankOne)

noncomputable example : (OrderedRankOne ⊕ Embedded) ≌ SitePointᵒᵖ :=
  siteClassification

noncomputable example : (OrderedRankOne ⊕ Embedded) ≌ SiteGeometry.InverseImage topology :=
  Geometric.classification

noncomputable example (H K : OrderedRankOne) :
    (H.obj ≃+o K.obj) ≃ (Zero.inverseImage H ≅ Zero.inverseImage K) :=
  Zero.inverseImageIso H K
```

1. [ScalingSite](ArithmeticTensor/ScalingSite.lean) uses all opens of the
   half-line, including the whole space. An arrow $U\to V$ carries a
   positive integer $n$ with $nU\subseteq V$. A sieve covers if it
   contains inclusions covering the open. The empty sieve covers the
   empty open, so the fiber there must be empty.
2. [ScalingSupport](ArithmeticTensor/ScalingSupport.lean) restricts a
   point to the whole space to recover a flat arithmetic action. The
   local fibers inject into that set. For each element, the opens
   carrying it form a completely prime filter. An open cover argument
   and Hausdorff separation identify it with the neighborhoods of a
   unique location. Dilations multiply this location and natural
   transformations preserve it.
3. [ScalingModel](ArithmeticTensor/ScalingModel.lean) and
   [ScalingClassification](ArithmeticTensor/ScalingClassification.lean)
   recover every point from a monotone additive map $H\to\mathbb R$.
   If $nx=mu$, then the location of $x$ is $m/n$ times that of $u$.
   Restricting the positive cone by location gives a natural isomorphism
   on all opens. [ScalingStrata](ArithmeticTensor/ScalingStrata.lean)
   splits the result according to whether the map is zero or strictly
   increasing. [ScalingPoints](ArithmeticTensor/ScalingPoints.lean)
   proves the displayed fiber formulas and the multiplication maps.
4. [SiteFibers](ArithmeticTensor/SiteFibers.lean) and
   [SiteGeometric](ArithmeticTensor/SiteGeometric.lean) prove the comparison
   for any small site in the chosen universe. A left exact left adjoint to
   sets extends along sheafification. Restriction to representables gives
   a flat functor, and covering sieve inclusions become isomorphisms under
   sheafification. The comparison with the original inverse image is
   natural on every sheaf. This proof also covers sites where representable
   presheaves need sheafification.

#### Tropical points and tensor automorphisms on the Scaling Site

[ScalingFunctions](ArithmeticTensor/ScalingFunctions.lean) uses local finite
maxima of functions $t\mapsto a+kt$ with $a\in\mathbb R$ and $k\in\mathbb Z$.
The empty maximum gives tropical zero. Pullback by $n$ multiplies each
slope by $n$. [ScalingScalars](ArithmeticTensor/ScalingScalars.lean) proves
descent for every covering sieve and supplies the internal commutative
semiring used by the page 5 theorem.

For a label $x$ over $U$ and a section $s$ on $U$, the character is

$
\chi([x,s])=s(\operatorname{loc}(x)).
$

[ScalingEvaluation](ArithmeticTensor/ScalingEvaluation.lean) proves this
formula descends to a semiring homomorphism on the stalk and commutes with
every map of inverse images between models. At an embedded point the
location is the real label itself. At zero it is independent of the label.

[ScalingConstants](ArithmeticTensor/ScalingConstants.lean) and
[ScalingCharacters](ArithmeticTensor/ScalingCharacters.lean) prove that
**fixing tropical constants** determines this character uniquely. A strict
inequality against a constant persists on a neighborhood. Applying the
character to the corresponding maximum shows that its value lies on
the same side of every separating constant as evaluation. At every point
a line of slope one and the constant with that value have distinct germs,
so evaluation loses information.

[ScalingValued](ArithmeticTensor/ScalingValued.lean) transports the result to
arbitrary inverse images, using the scalar map shared with the Arithmetic
Site in [PointScalarMap](ArithmeticTensor/PointScalarMap.lean). The groupoid
of points over $\mathbb T$ is the core of the two summands above. The
constant condition is specific to this relative statement. The geometric
classification made no assumption about a character.

[ScalingReconstruction](ArithmeticTensor/ScalingReconstruction.lean) now
applies the general theorem to **all** internal semimodules. For the
canonical evaluations every inverse-image isomorphism respects the
character. Thus the same two automorphism results hold for tensor fibers
with the group operation given by composition.

```lean
import ArithmeticTensor

open CategoryTheory ArithmeticTensor ArithmeticTensor.ScalingSite
open ArithmeticTensor.ArithmeticSite (OrderedRankOne)

noncomputable example : Core (OrderedRankOne ⊕ Embedded) ≌ Valued :=
  Valued.classification

example (S : Embedded) : Subsingleton (Aut S.model.evaluated) :=
  S.tensorAut

noncomputable example (H : OrderedRankOne) :
    Aut (Zero.model H).evaluated ≃* Aut H :=
  Zero.tensorAut H
```

#### Scaling Site scalar stalks on page 4

[ScalingStalks](ArithmeticTensor/ScalingStalks.lean) proves the two
identifications as **semiring isomorphisms**. The source is the inverse
image of the structure sheaf constructed above. The theorem
`Geometric.stalk_cases` applies to any geometric inverse image.
`Valued.stalk_cases` also identifies the character of any point over
$\mathbb T$.

| Point | Scalar represented by a label and a local section | Character |
| --- | --- | --- |
| Embedded $H\subseteq\mathbb R$ | $[x,s]\mapsto [t\mapsto s(xt)]_1$ with $x\in H_{>0}$ | Value at $1$ |
| Abstract $H$ at zero | $[h,a+kt]\mapsto(a,kh)$ with $h\in H_{>0}$ and $k\in\mathbb Z$ | First coordinate |

Both maps preserve the extra element $-\infty$. In the zero row the affine
formula is needed only on a neighborhood of the endpoint.

```lean
import ArithmeticTensor

open ArithmeticTensor ArithmeticTensor.ScalingSite
open ArithmeticTensor.ArithmeticSite (OrderedRankOne)
open scoped ArithmeticTensor

noncomputable example (S : Embedded) :
    S.inverseImage.obj scalars.obj ≃+* slopeGerms S.val :=
  S.stalkEquiv

example (S : Embedded) (s : S.model.stalk scalars.obj) :
    (S.stalkEquiv s).val.value = S.model.character s :=
  S.atOne_stalkEquiv s

noncomputable example (H : OrderedRankOne) :
    (Zero.inverseImage H).obj scalars.obj ≃+* MaxPlus (ℝ ×ₗ H.obj) :=
  Zero.stalkEquiv H

example (H : OrderedRankOne) (s : (Zero.model H).stalk scalars.obj) :
    LexScalar.project H.obj (Zero.stalkEquiv H s) = (Zero.model H).character s :=
  Zero.project_stalkEquiv H s
```

**Common comparison.** [ScalingStages](ArithmeticTensor/ScalingStages.lean)
uses the sheafified representable to prove that passage to a germ is a
semiring homomorphism. Each element has a representative by an integral
chart. At a fixed label, two charts represent the same element exactly
when they agree near the label's location. [ScalingPresentation](ArithmeticTensor/ScalingPresentation.lean)
reduces comparisons at different labels to this case using a common
predecessor and dilation.

**Positive labels.** [ScalingSlopes](ArithmeticTensor/ScalingSlopes.lean)
defines a subsemiring of Mathlib's neighborhood germs at $1$ on the
half-line. A representative is a finite maximum of affine functions with
real intercepts and slopes in $H$. Every such maximum comes from an
integral chart because finitely many slopes have a common positive unit in
$H$. [ScalingEmbeddedStalk](ArithmeticTensor/ScalingEmbeddedStalk.lean)
proves that extending a section arbitrarily outside its open gives the
same germ after rescaling. Inclusions of subgroups preserve the underlying
germ.

[ScalingSides](ArithmeticTensor/ScalingSides.lean) and
[ScalingSlopeData](ArithmeticTensor/ScalingSlopeData.lean) give a unique
normal form for each finite germ. With value $a$ and slopes $\ell\le r$
in $H$ it is the germ of
$\max(a+\ell(t-1),a+r(t-1))$. A maximum of two germs with equal values
takes the smaller left slope and larger right slope. Tropical multiplication
adds the values and the two slopes. `Embedded.slopeEquiv` records these
coordinates with a separate bottom element.

**The endpoint.** [ScalingLex](ArithmeticTensor/ScalingLex.lean) uses
Mathlib's lexicographic product. [ScalingOutgoing](ArithmeticTensor/ScalingOutgoing.lean)
and [ScalingInitialSlope](ArithmeticTensor/ScalingInitialSlope.lean) show
that the larger intercept wins near zero, with the larger outgoing slope
breaking a tie. [ScalingZeroStalk](ArithmeticTensor/ScalingZeroStalk.lean)
proves that changing $h$ to $nh$ has the same effect as pulling back the
chart by $t\mapsto nt$. An ordered embedding $f$ acts by
$(a,b)\mapsto(a,f(b))$.

### Finite free representations on pages 6–7

All declarations here are in `ArithmeticTensor.FiniteFree`.
[FiniteSystems.lean](ArithmeticTensor/FiniteSystems.lean) uses the chosen
bases of page 6. An object `System M R σ` has a finite index type and
invertible matrices satisfying

$$
 A_1=1,\qquad A_{mn}=A_m\,\sigma_m(A_n).
$$

A morphism from $X$ to $Y$ is any rectangular matrix $B$ with
$B A^X_n=A^Y_n\sigma_n(B)$. The index type may be empty.
[FiniteLinearization.lean](ArithmeticTensor/FiniteLinearization.lean)
proves the universal property of scalar extension in these coordinates.
The linearization is an isomorphism, and `System.linearIntertwiners`
identifies morphisms with all linear maps commuting with the semilinear
operators. For a trivial scalar action the category is called `Rep M R`.

#### Matrices and removal of integral weights

[MonomialMatrix.lean](ArithmeticTensor/MonomialMatrix.lean) proves
`inverse_shape` for rectangular mutual inverses and
`isUnit_iff_monomial` for square matrices over any nontrivial idempotent
commutative semiring without zero divisors. Each diagonal entry of $AB=1$
provides a nonzero product. The off-diagonal entries of $BA=1$ then
force all other entries of that row of $A$ to vanish. The resulting
permutation takes columns to rows, with the unit weights indexed by rows.

[IntegralWeights.lean](ArithmeticTensor/IntegralWeights.lean) proves
`integral_primitive` for permutation cocycles $a_{mn}=a_m+mP_ma_n$.
Choose $N>1$ a power of two with $P_N=1$. Comparing $Nn$ with $nN$
and specializing at $n=N-1$ gives the integral vector

$$
 b=a_{N-1}-P_{N-1}a_N,\qquad a_N=(1-N)b,\qquad a_n=b-nP_nb .
$$

The diagonal isomorphism `Split.gauge` reduces to the identity.
`Split.constant_entries` uses a common power of two for both permutation
actions to recover all intertwiners. The two coefficient calculations are

* [ArithmeticFree.lean](ArithmeticTensor/ArithmeticFree.lean) uses
  Frobenius on $\mathbb Z_{\max}$ and sends every finite scalar to
  $1_{\mathbb B}$. The Boolean semifield is the max-plus extension of
  the trivial ordered group. Its invertible matrices are permutations.
* [ScalingGlobal.lean](ArithmeticTensor/ScalingGlobal.lean) uses
  `ScalingSite.functions whole`, with pullback along dilations and
  evaluation at zero. A chart realizing an affine germ dominates that
  affine function. Applying this to a unit and its inverse proves that
  the locus of agreement with its initial affine germ is both open and
  closed. Thus every global unit has one integral slope on the entire
  ray. Invariance under any dilation greater than one forces a section
  to be constant by iteration toward zero.

[RationalActions.lean](ArithmeticTensor/RationalActions.lean) proves
unique extension from positive integers to $D=\mathbb Q_{>0}^{\times}$
by clearing denominators. [FiniteTensor.lean](ArithmeticTensor/FiniteTensor.lean)
and [FiniteMonoidal.lean](ArithmeticTensor/FiniteMonoidal.lean) give
Mathlib symmetric monoidal structures with Kronecker products, and
braided strong monoidal forward functors for the equivalences

| Lean declaration | Source | Target |
| --- | --- | --- |
| `arithmeticEquivalence` | `ArithmeticFree` | `Rep D Boolean` |
| `scalingEquivalence` | `ScalingFree` | `Rep D TropicalReal` |

[ScalingFrames.lean](ArithmeticTensor/ScalingFrames.lean) proves that
the global matrices are equivalent to transition data over every site
arrow in a chosen global frame. Ordinary inclusions act by restriction.
[ScalingFreeSheaf.lean](ArithmeticTensor/ScalingFreeSheaf.lean) constructs
the sheaf of sections and proves descent by first undoing the transition
matrices. The resulting coordinates glue by scalar sheaf descent.
`Scaling.linearMaps` identifies the global intertwiners with all
sectionwise linear natural maps. Global freeness on the whole half-line
is a hypothesis throughout.

#### Tensor automorphisms at fixed tropical scalars

[FiniteFiber.lean](ArithmeticTensor/FiniteFiber.lean) takes values in
based finite free tropical semimodules, presented as representations of
the trivial group. `monoidalAut` is the subgroup of natural automorphisms
whose forward map satisfies Mathlib's `NatTrans.IsMonoidal`.
[FiniteDuality.lean](ArithmeticTensor/FiniteDuality.lean) proves the
following isomorphisms of abstract groups, with $W=\operatorname{Hom}_{\rm Ab}(D,\mathbb R)$.

| Lean declaration | Scalar map | Tensor automorphism group |
| --- | --- | --- |
| `arithmeticDual` | $\mathbb Z_{\max}\to\mathbb B\to\mathbb T$ | $\widehat D$ |
| `scalingDual` | evaluation at $0$ | $\widehat D\times\operatorname{Hom}_{\rm Ab}(W,\mathbb R)$ |

1. [CharacterWeights.lean](ArithmeticTensor/CharacterWeights.lean) obtains
   the character at each coordinate from $a_{g^k}/k$ for a common exponent
   $k$ of the finite permutation group. The residual cocycle vanishes on
   stabilizers and is a coboundary by a choice of orbit representatives.
   [WeightedMaps.lean](ArithmeticTensor/WeightedMaps.lean) proves that
   intertwiners vanish between distinct weights and are invariant under
   the simultaneous permutation action.
2. [FiniteQuotients.lean](ArithmeticTensor/FiniteQuotients.lean) uses
   Mathlib's `ProfiniteGrp.ProfiniteCompletion.completion` for `Hat`.
   A common finite quotient lets one representative act on several
   finite sets at once. [WeightedSymmetry.lean](ArithmeticTensor/WeightedSymmetry.lean)
   recovers the compatible family from regular quotients and the additive
   functional from character lines. The orbit map from a regular quotient
   tensored with a line determines the action on each basis vector.
3. [FiniteModels.lean](ArithmeticTensor/FiniteModels.lean) presents
   every original system by such a weighted finite set. The formula
   commutes with every intertwiner, so transport through the presentations
   gives a well-defined monoidal natural isomorphism. No continuity or
   real linearity is required of the additive functional.
4. [FiniteLines.lean](ArithmeticTensor/FiniteLines.lean) proves that every
   arithmetic line is trivial and classifies the scaling character lines.
   The characters $\beta\log n$ give pairwise nonisomorphic lines as
   $\beta$ varies. `rationalPoint_action` identifies the action of $d\in D$
   with its profinite image and evaluation of characters at $d$.

### A tensor at a single place on page 8

For a number field $K$, [PlaceValue.lean](ArithmeticTensor/PlaceValue.lean)
uses both the infinite places and the finite places of $K$. The projection
$\pi_v\colon\mathbb A_K\to K_v$ is continuous, using the restricted product
topology at finite places. The section has value

$$
s_v(a)=\log\lVert a_v\rVert,\qquad \log 0=-\infty.
$$

`Place.value` applies the inverse tropical exponential to the nonnegative
norm. This gives continuity at zero as well as multiplicativity.
On principal adèles `Place.norm_principal` identifies the norm with the
chosen absolute value. The resulting character of $K^\times$ acts by
translation by $\log|k|_v$.

[CharacterLine.lean](ArithmeticTensor/CharacterLine.lean) twists transport
on continuous tropical germs by a character. An equivariant continuous
function defines a morphism from the tensor unit. In
[PlaceTensor.lean](ArithmeticTensor/PlaceTensor.lean), `Place.tensor` is
this morphism for $s_v$, `tensor_value` computes its evaluated vector
in the line's frame, and `transport` computes the action on every vector.
[LinearStabilizer.lean](ArithmeticTensor/LinearStabilizer.lean) identifies
the full linear group of a free line with the units of the scalar
semiring. Over $\mathbb T$ these are the translations by $(\mathbb R,+)$.

[PlaceComparison.lean](ArithmeticTensor/PlaceComparison.lean) uses
`adeleIsotropy` to identify the source of the comparison as a group.
In translation coordinates the results are

| Adèle | Local stabilizer | Image of tensor automorphisms on all sheaves |
| --- | --- | --- |
| $a_v\ne 0$ | $\{0\}$ | $\{0\}$ |
| $a_v=0$, $a\ne 0$ | $\mathbb R$ | $\{0\}$ |
| $a=0$ | $\mathbb R$ | $\{\log\lvert k\rvert_v\mid k\in K^\times\}$ |

`Place.punctured` realizes the middle row at **every** place, with
coordinate one everywhere else. `Place.nonextendible` rules out every
nonidentity translation in that row. The image at the origin is countable
because $K$ is finite dimensional over $\mathbb Q$. Taken together the
three cases give `Place.comparison_surjective_iff`.

```lean
import ArithmeticTensor

open ArithmeticTensor NumberField
open scoped ArithmeticTensor NumberField.AdeleRing

example {K : Type} [Field K] [NumberField K] (v : Place K) (a : 𝔸[K]) :
    Function.Surjective (v.comparison a) ↔ v.coord a ≠ 0 :=
  v.comparison_surjective_iff a
```

#### Several factors and several marked tensors

[MarkedTensor.lean](ArithmeticTensor/MarkedTensor.lean) constructs the
comparison by evaluating a tensor automorphism at a sheaf. Naturality
at $t\colon\mathbf 1\to E$ and preservation of the unit vector imply that
it fixes $t_x$. The same argument holds after scalar extension, with
marked vector $1\otimes t_x$. For the single-place line over any
commutative $\mathbb T$-algebra $A$, the stabilizer is trivial when
$a_v\ne 0$ and is the full linear group of the extended line otherwise.

[TensorStabilizer.lean](ArithmeticTensor/TensorStabilizer.lean) defines
`ESheaf.Word` for finite parenthesized products, including the unit and
repeated factors. Each label has one basis change. `splitOver` identifies
the extended fiber of a product with the tensor product of the extended
fibers. In these coordinates `Word.mem_prod` gives the equation
$(g\otimes h)t_x=t_x$. The monoidal square `evaluateOver_tensor` and
induction on the word give `Word.comparison` with codomain
$G_{t,x}(A)$. For any family of words, `jointComparison` lands in the
intersection of their stabilizers.

### Which tensors descend on page 2

[AdeleDescent.lean](ArithmeticTensor/AdeleDescent.lean) treats the full action
groupoid $K^\times\ltimes\mathbb A_K$. For number fields use the theorem
names below in `ArithmeticTensor`. For global function fields use the
same names in `ArithmeticTensor.FunctionAdeles`.

Let $T=E_1\otimes\cdots\otimes E_d$. The theorem `adeleTensorDescends_iff`
says that a family $s(a)\in T_a$ of stalk elements comes from a unique
morphism $\mathbf 1\to T$ precisely when it is a global section on the
adèle ring and satisfies

$$
s(ka)=\bigl(\rho_{1,k}(a)\otimes\cdots\otimes\rho_{d,k}(a)\bigr)s(a)
\qquad(k\in K^\times,\ a\in\mathbb A_K).
$$

There is no rank hypothesis here. [SectionDescent.lean](ArithmeticTensor/SectionDescent.lean)
constructs the bijection `ESheaf.sectionEquiv` by evaluating a morphism
on $1$. Its inverse sends a scalar germ $c$ to $c\,s(a)$. For a known
section, `ESheaf.section_descends_iff` leaves just the transport equation.
[TensorDescent.lean](ArithmeticTensor/TensorDescent.lean) computes that
transport recursively on `ESheaf.Word`, including the empty product,
arbitrary parentheses and repeated factors.

#### Evaluated fibers

For finite locally free factors, `adeleEvaluatedDescends_iff` gives the
same criterion for $v(a)\in\omega_a(T)$ with continuity in local frames
in place of the section condition. `Word.marked_diagonal` proves necessity
of the transport equation for arbitrary factors. The converse after
evaluation uses finite local freeness in two steps.

1. [LocalFrame.lean](ArithmeticTensor/LocalFrame.lean) and
   [TensorFrame.lean](ArithmeticTensor/TensorFrame.lean) construct frames
   and their products. [ContinuousSection.lean](ArithmeticTensor/ContinuousSection.lean)
   proves that continuous coordinates give local representatives and that
   every representative has continuous coordinates in every local frame.
2. [FiberDescent.lean](ArithmeticTensor/FiberDescent.lean) glues those
   representatives. Equality of evaluated values on a neighborhood gives
   equality of the germs at its center. The same argument lifts equivariance
   from the values to the resulting section.

Equivalently, `adeleTensorIsoDescends_iff` tests the continuous family
against all tensor isomorphisms $\eta\colon\omega_a\cong\omega_b$ of the
full fiber functors. Naturality gives $v(b)=\eta_T v(a)$. The converse
uses the tensor isomorphism of each multiplication arrow.

#### Mixed powers

[DualCharts.lean](ArithmeticTensor/DualCharts.lean) and
[DualSheaf.lean](ArithmeticTensor/DualSheaf.lean) construct the finite
locally free dual. [DualFiber.lean](ArithmeticTensor/DualFiber.lean)
identifies its evaluated fiber with the linear dual and proves the
inverse-transpose formula $\ell\mapsto\ell\circ\rho_{k^{-1}}(ka)$.

For a finite locally free input $P$ and arbitrary output $Q$,
[Mixed.tensorHomEquiv](ArithmeticTensor/MixedTensor.lean) identifies
$\operatorname{Hom}(\mathbf 1,P^\vee\otimes Q)$ with
$\operatorname{Hom}(P,Q)$ by contraction. For tensor words $P,Q$,
`adeleMixedDescends_iff` asks that the stalk maps $f_a$ preserve local
sections and satisfy $f_{ka}\rho^P_k(a)=\rho^Q_k(a)f_a$.
When both objects are finite locally free,
[ESheaf.mixed_fiber_descends_iff](ArithmeticTensor/MixedFiber.lean)
gives the evaluated version with continuity in the frames of
$P^\vee\otimes Q$.

#### Why both tests matter

On a [character line](ArithmeticTensor/LineDescent.lean), descent means
that $f$ is continuous and $f(ka)=\chi(k)f(a)$. These examples apply
to both families of global fields.

| Family in line coordinates | Continuous | Equivariant | Descends |
| --- | --- | --- | --- |
| Page 8 local value on the place line | Yes | Yes | Uniquely |
| Constant tropical unit on the same line | Yes | No | No |
| Indicator of the origin on the trivial line | No | Yes | No |

Every multiplier fixes the origin. At any place the character is
nontrivial, so `Place.every_tensor_zero` forces the tropical zero there
for every descended tensor. On the trivial line, the
[origin indicator](ArithmeticTensor/OriginDescent.lean) descends exactly
when the origin is isolated. Varying one coordinate in a nondiscrete
completion proves that the origin is never isolated in either adèle ring.

### The complex crossed product on page 2

For a number field, `adeleCrossedProduct K` is the full crossed product
$C_0(\mathbb A_K,\mathbb C)\rtimes K^\times$. For a finite extension of
$F(X)$ with $F$ finite, use `FunctionAdeles.adeleCrossedProduct F K`.
[Both specializations](ArithmeticTensor/AdeleCrossedProduct.lean) use the
same action on the entire adèle ring as the tropical construction. The
group is discrete. The analytic representation category uses Hilbert
spaces and bounded linear intertwiners.

[Covariant](ArithmeticTensor/Covariant.lean) defines
$\alpha_k f(a)=f(k^{-1}a)$ by inverse pullback. A pair consists of a
complex star representation $\pi$ of $C_0$ and a unitary representation
$U$ with $U_k\pi(f)=\pi(\alpha_k f)U_k$. Here are the conjugation law
and the universal property, as checked in the test suite.

```lean
open ArithmeticTensor ArithmeticTensor.Crossed NumberField
open scoped ZeroAtInfty NumberField.AdeleRing

variable {K : Type} [Field K] [NumberField K]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

example (P : adeleCovariant K H) (k : Kˣ) (f : C₀(𝔸[K], ℂ)) :
    P.op k * P.π f * P.op k⁻¹ = P.π (translate k f) :=
  adeleCovariance P k f

example (P : adeleCovariant K H) :
    ∃! ρ : adeleCrossedProduct K →⋆ₙₐ[ℂ] (H →L[ℂ] H),
      ∀ k f, ρ (monomial k f) = P.π f * P.op k :=
  adeleIntegratedForm P
```

#### The full norm and the dense algebra

[CrossedProduct](ArithmeticTensor/CrossedProduct.lean) constructs
`Crossed.Full G X` for any discrete group acting by homeomorphisms.
It sends $f\delta_g$ to the family $(\pi(f)U_g)_{(\pi,U)}$ in the bounded
product of operator algebras. The norm of each component is at most
$\|f\|_\infty$. The norm closure of their linear span carries Mathlib's
`NonUnitalCStarAlgebra` structure. No unit or group elements in the
coefficient algebra are required. The universal norm ranges over
covariant pairs on Hilbert spaces in the same Lean universe as $G$.
For abelian $G$, the comparison below proves that the regular
representations already give this norm.

[CrossedCoefficients](ArithmeticTensor/CrossedCoefficients.lean) gives a
dense, injective map `polynomial` from `G →₀ C₀(X, ℂ)`. Its multiplication
and involution follow from

$$
(f\delta_g)(h\delta_k)=f\,\alpha_g(h)\delta_{gk},\qquad
(f\delta_g)^*=\alpha_{g^{-1}}(\bar f)\delta_{g^{-1}}.
$$

The [regular pair at $x$](ArithmeticTensor/OrbitRepresentation.lean)
acts on $\ell^2(G)$ by $(\pi_x(f)U_g\xi)(j)=f(jx)\xi(g^{-1}j)$.
For a finite sum $a$, its matrix entry in row $1$ and column $g^{-1}$
is $a_g(x)$, even when $x$ is fixed by the whole group.
Thus $\|a_g\|_\infty\leq\|a\|\leq\sum_k\|a_k\|_\infty$ and
`fourier g` extends coefficient extraction contractively to the completion.
In particular the copy of $C_0$ at the identity is isometric.

#### Recovering covariant representations

[Integration](ArithmeticTensor/IntegratedForm.lean) sends each pair to
the unique star representation with $f\delta_g\mapsto\pi(f)U_g$.
[Recovery](ArithmeticTensor/CrossedRecovery.lean) starts from a
nondegenerate representation $\rho$, meaning that the vectors
$\rho(a)\xi$ have dense linear span. The coefficient action is
$\pi(f)=\rho(f\delta_1)$. On the dense family $\rho(f\delta_g)\xi$,
the required $U_k$ sends each vector to
$\rho(\alpha_k(f)\delta_{kg})\xi$. Preservation of the Gram matrix
gives an [isometric extension](ArithmeticTensor/HilbertTotal.lean), and
the group law gives its inverse. This recovers the unitaries without
evaluating $\rho$ at a formal $\delta_k$.

[CrossedCorrespondence](ArithmeticTensor/CrossedCorrespondence.lean)
proves both inverse identities under nondegeneracy and characterizes
the intertwiners. [CrossedCategory](ArithmeticTensor/CrossedCategory.lean)
bundles the Hilbert spaces and proves that integration is an equivalence
`Covariant G X ≌ Representation G X`. It leaves each underlying Hilbert
space and bounded intertwining operator unchanged.

The [number field](ArithmeticTensor/AdeleCompact.lean) and
[function field](ArithmeticTensor/FunctionCompact.lean) proofs of local
compactness reduce to [finite covers of local unit balls](ArithmeticTensor/CompactUnitBall.lean).
For a prime ideal use representatives modulo the ideal. At a function
field place choose a pole $x$ and bound the size of a family independent
over $F$ modulo the ball of radius $|x|^{-1}$ by $[K:F(x)]$.
[Separation by $C_0$ functions](ArithmeticTensor/CrossedSeparation.lean)
then proves [nondegeneracy of every regular pair and noncommutativity](ArithmeticTensor/AdeleAnalytic.lean)
for both fields. For $k\ne 1$, take $f(1)=1$ and $f(k^{-1})=0$.
The two products of $f\delta_1$ and $f\delta_k$ have different
$k$-coefficients at the unit adèle.

#### The full and reduced norms agree

[AdeleReduced](ArithmeticTensor/AdeleReduced.lean) identifies the two
complex crossed products by the canonical map

$$
q\colon C_0(\mathbb A_K)\rtimes K^\times
  \longrightarrow C_0(\mathbb A_K)\rtimes_r K^\times,
\qquad f\delta_k\longmapsto f\delta_k.
$$

`adeleFullReducedEquiv K` and `FunctionAdeles.adeleFullReducedEquiv F K`
are complex star algebra equivalences. The corresponding
`adeleFullReduced_isometry` proofs give equality of norms. In particular,
the regular representations compute the universal norm on the completion.

```lean
open ArithmeticTensor ArithmeticTensor.Crossed NumberField
open scoped NumberField.AdeleRing

noncomputable section

example : adeleCrossedProduct ℚ ≃⋆ₐ[ℂ] adeleReducedCrossedProduct ℚ :=
  adeleFullReducedEquiv ℚ

example {K : Type} [Field K] [NumberField K] (a : adeleCrossedProduct K) :
    ‖a‖ = ⨆ x : 𝔸[K], ‖(Orbit.regular Kˣ x).integrated a‖ :=
  adeleRegularNorm a

end
```

[ReducedCrossedProduct](ArithmeticTensor/ReducedCrossedProduct.lean)
constructs the reduced algebra directly in the bounded product of
$B(\ell^2(G))$ over all $x\in X$. Each factor uses the whole source
fiber $G$, including at the fixed point $0$. The norm closure of the
star algebra generated by the regular monomials gives `Reduced G X`.
Evaluating the universal representation in these pairs defines the
contractive map `reduction G X` with dense image.

The proof of [norm equality](ArithmeticTensor/FullReduced.lean) works
for every discrete abelian group acting by homeomorphisms. Take a
finite sum $a$ supported in a finite symmetric set $S$. The regular
matrix entries bound each coefficient by $\|q(a)\|$. Hence
$\|a\|\le |S|\,\|q(a)\|$. Iterating $b\mapsto b^*b$ squares both norms
by the C*-identity. After $k$ iterations the
[group support](ArithmeticTensor/CrossedSupport.lean) lies in $S^n$
for $n=2^k$. The [norm bound](ArithmeticTensor/RegularNorm.lean) becomes

$$
\|a\|^n \le |S^n|\,\|q(a)\|^n
    \le (n+1)^{|S|}\,\|q(a)\|^n.
$$

[AbelianGrowth](ArithmeticTensor/AbelianGrowth.lean) proves the last
inequality by counting the possible multiplicities of each letter.
If $\|q(a)\|<\|a\|$, the polynomial factor times
$(\|q(a)\|/\|a\|)^n$ tends to zero, contradicting the bound. Equality
extends by density. Completeness makes the isometric image closed,
so the map is surjective as well.

[RegularEntries](ArithmeticTensor/RegularEntries.lean) proves that the
matrix entry in row $i$ and column $j$ at $x$ is
$\widehat a_{ij^{-1}}(i\cdot x)$ for every element of the completion.
Thus the Fourier coefficients determine $a$, and
$\widehat{a^*a}_1=0$ implies $a=0$. [ReducedRepresentation](ArithmeticTensor/ReducedRepresentation.lean)
proves uniqueness of the reduced integrated form and transports the
equivalence of nondegenerate representation categories, preserving each
Hilbert space and bounded intertwining operator.

### Reconstruction for adèles on page 3

For a number field $K$, the library proves the reconstruction theorem of
page 3 for **all equivariant semimodule sheaves**. For any two adèles $a,b$,

$$
\operatorname{Iso}^{\otimes}(\omega_a,\omega_b)
\simeq \{k\in K^\times \mid k\cdot a=b\}.
$$

The right side uses multiplication on the full adèle ring. At the origin the
tensor automorphisms correspond to all of $K^\times$. At any nonzero adèle
there is only the identity. Composition corresponds to multiplication.

The main entry point is
[`adeleMonoidalReconstruction`](ArithmeticTensor/AdeleReconstruction.lean).
The following example uses Mathlib's natural isomorphisms and
`CategoryTheory.NatTrans.IsMonoidal`.

```lean
import ArithmeticTensor

open ArithmeticTensor CategoryTheory NumberField
open scoped ArithmeticTensor NumberField.AdeleRing

noncomputable example {K : Type} [Field K] [NumberField K] (a b : 𝔸[K]) :
    {η : adeleFiber a ≅ adeleFiber b // η.hom.IsMonoidal} ≃
      {k : Kˣ // k • a = b} :=
  adeleMonoidalReconstruction a b
```

#### How the proof works

1. [Sheaf](ArithmeticTensor/Sheaf.lean) defines `Scalars` and `ESheaf`
   using the étale description by stalks and local sections. Every germ
   extends locally and equal germs of sections agree on a neighborhood.
   `ESheaf.glue` proves unique gluing for arbitrary open covers.
   [ContinuousScalars](ArithmeticTensor/ContinuousScalars.lean) realizes
   the structure sheaf by continuous function germs. Its sections are
   characterized by `sections_iff`. [TropicalTopology](ArithmeticTensor/TropicalTopology.lean)
   supplies the order topology, including continuity at minus infinity.
2. [Fiber](ArithmeticTensor/Fiber.lean) constructs the functor `omega`
   using $R\otimes_{\mathcal O_x}E_x$. The universal property `desc` and
   `fiber_ext` let us work on germs. The transport maps form natural
   isomorphisms satisfying the identity and composition laws.
3. [Free](ArithmeticTensor/Free.lean) and [Generators](ArithmeticTensor/Generators.lean)
   construct $P_U$, prove the basis formula after evaluation, and construct
   the equivariant morphism $P_U\to E$ associated to a local section.
4. [Rigidity](ArithmeticTensor/Rigidity.lean) proves a strengthening for
   nontrivial commutative semirings with idempotent addition and no zero
   divisors. Take a nonzero term of the image of a basis vector. Its inverse
   image is bounded by the original vector in the order $v\le w$ defined
   by $v+w=w$. It can therefore have only the original label. The
   augmentation fixes the weight. This argument needs only naturality,
   invertibility and the unit condition. The earlier coalgebra proof below
   applies to more general coefficients.
5. [Reconstruction](ArithmeticTensor/Reconstruction.lean) uses naturality
   for $P_U\to P_X$ in both directions. The open sets distinguish points
   by $T_0$. Naturality for $P_U\to E$ then determines the action on every
   germ. `isTensor_iff_unital` shows that every unital natural isomorphism
   in this setting is tensorial.
6. [FiberGroupoid](ArithmeticTensor/FiberGroupoid.lean) proves an equivalence
   of the action groupoid with the groupoid of the family of fiber functors.
   [AdeleReconstruction](ArithmeticTensor/AdeleReconstruction.lean) specializes
   the result, identifies the action on arbitrary vectors, and computes
   isotropy at zero and at nonzero adèles.

#### Tensor structure and comparison

[TensorGerms](ArithmeticTensor/TensorGerms.lean) proves open agreement of
local tensor expressions by constructing a balanced map into additive
germs. [SheafTensor](ArithmeticTensor/SheafTensor.lean) proves the universal
property for all equivariant [bilinear pairings](ArithmeticTensor/Pairing.lean).
[TensorComparison](ArithmeticTensor/TensorComparison.lean) constructs the
linear equivalence
$\omega_x(E)\otimes_R\omega_x(F)\simeq\omega_x(E\otimes_{\mathcal O}F)$
and proves that preservation of all pairings and the unit agrees with the
ordinary tensor and unit squares.

[TensorStructure](ArithmeticTensor/TensorStructure.lean) and
[MonoidalSheaf](ArithmeticTensor/MonoidalSheaf.lean) give Mathlib's
`SymmetricCategory` instance. [MonoidalFiber](ArithmeticTensor/MonoidalFiber.lean)
checks strong monoidal coherence, preservation of symmetry and
`isTensor_iff_isMonoidal`. Mathlib's monoidal instance on `SemimoduleCat`
uses a common universe for scalars and carriers, so this last interface
uses $K$ in `Type`. The explicit tensor comparisons, `adeleReconstruction`
and `adeleFiberGroupoidEquivalence` also handle $K$ in a higher universe.

### Global function fields on pages 2–3

The namespace `ArithmeticTensor.FunctionAdeles` treats a finite field
$F$ and a finite extension $K/F(X)$. Mathlib calls the latter hypothesis
`FunctionField F K`. The scalar tower records the compatible map $F\to K$.
There is no separability assumption. For every pair of adèles the following
is the [reconstruction theorem](ArithmeticTensor/FunctionReconstruction.lean)
in Mathlib's monoidal interface.

```lean
import ArithmeticTensor

open CategoryTheory ArithmeticTensor.FunctionAdeles
open scoped ArithmeticTensor

noncomputable example {F K : Type} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K] [FunctionField F K]
    (a b : AdeleRing F K) :
    {η : adeleFiber a ≅ adeleFiber b // η.hom.IsMonoidal} ≃
      {k : Kˣ // k • a = b} :=
  adeleMonoidalReconstruction a b
```

#### Constructing the full adèle ring

* [FunctionPlaces](ArithmeticTensor/FunctionPlaces.lean) takes all
  nontrivial real absolute values on $K$ modulo equivalence. Each is
  trivial on nonzero constants and ultrametric. We choose a representative
  per place for the completion and local norm. The order of absolute
  values, in particular the test $|x|_v\le 1$, is invariant under this choice.
* [FunctionPoles](ArithmeticTensor/FunctionPoles.lean) proves the
  finiteness needed to put **every** field element into the restricted
  product. If $x$ has a pole, it is transcendental over $F$. At its
  poles, comparison on $F(x)$ is determined by degrees. Weak approximation
  separates a finite set of these places by elements of $K$ that are
  linearly independent over $F(x)$. Thus `pole_bound` bounds the size
  of each such set by $[K:F(x)]$, which is finite.
* [FunctionInfinity](ArithmeticTensor/FunctionInfinity.lean) extends
  absolute values through algebraic extensions using the spectral norm
  on an algebraic closure of the completion. Applied to the degree
  valuation, this proves the set of places over infinity is nonempty.
  It is finite by `finite_poles`. [FunctionBoundary](ArithmeticTensor/FunctionBoundary.lean)
  extends the $X$-adic absolute value to exhibit a place outside this set.
* [FunctionAdeleRing](ArithmeticTensor/FunctionAdeleRing.lean) forms
  $\prod'_v(K_v,\mathcal O_v)$ with $\mathcal O_v=\{z:\|z\|\le 1\}$
  and Mathlib's cofinite restricted product topology. The local rings
  are open, the resulting topological ring is Hausdorff, the diagonal
  is injective, and multiplication by each $k\in K^\times$ is continuous.
  The diagonal uses `finite_poles` directly.

#### What the fibers recover

`adeleScalars` uses continuous max-plus germs. `existsUnique_multiplier`
identifies each monoidal natural isomorphism with transport by a unique
field unit. `adeleMonoidalReconstruction_apply` computes every component
on every equivariant semimodule sheaf. The explicit `TensorIso` version,
`adeleReconstruction`, also works with $K$ in a higher universe.
`adeleReconstruction_comp` gives the multiplier of a composite and
`adeleFiberGroupoidEquivalence` identifies the two abstract groupoids.
[FunctionIsotropy](ArithmeticTensor/FunctionIsotropy.lean) proves the
group isomorphism with the stabilizer. At zero, `monoidalAutZero`
identifies the group with $K^\times$. Away from zero, `tensorAut_eq_one`
proves triviality, even on the nonunit `finitePart` that is zero over
infinity and one at every finite place.

[FunctionPresentation](ArithmeticTensor/FunctionPresentation.lean) equips
the recovered tensor arrows with the additional topology of page 3.
`TensorArrow.presentation` is a homeomorphism with the disjoint union
of one copy of the source space for each multiplier. Both source and
target are local homeomorphisms. Identity, inversion and composition
are continuous, with composable pairs carrying the subspace topology.
The choice of topology is explicit and separate from abstract reconstruction.

[LocallyFree](ArithmeticTensor/LocallyFree.lean) defines finite local
frames and proves joint faithfulness for maps into a finite locally
free sheaf. [FunctionLocal](ArithmeticTensor/FunctionLocal.lean) applies
this to $\mathcal V_K$ and realizes the local log norms as continuous
tropical sections. On the corresponding line a recovered multiplier
acts by translation by $\log|k|_v$. If $a_v=0$, the section and the
zero map agree on the fiber at $a$ and differ at $1$. Thus a single
evaluation can fail to be faithful even on $\mathcal V_K$. The
reconstruction theorem uses the full category $\mathcal C_K$.

[UnitAction](ArithmeticTensor/UnitAction.lean) proves the symmetry
argument for commutative algebras. [Idele](ArithmeticTensor/Idele.lean)
and [FunctionIdele](ArithmeticTensor/FunctionIdele.lean) specialize it
to both kinds of global field. Two idèles give naturally isomorphic
functors exactly when they have the same class in
$\mathbb A_K^\times/K^\times$.

### Algebraic results and the regular object

Import `ArithmeticTensor.Tropical` for the group-like theorem alone. Use
`open scoped ArithmeticTensor` to enable the max-plus instances.

| Module | Main declarations in `ArithmeticTensor` | Result |
| --- | --- | --- |
| [GroupLike](ArithmeticTensor/GroupLike.lean) | `isGroupLikeElem_iff_existsUnique`, `basisEquivGroupLike` | The normalized group-like elements are exactly the basis vectors. |
| [Tropical](ArithmeticTensor/Tropical.lean) | `tropical_groupLike_iff`, `tropical_diagonal_counit_iff` | The unique finite coefficient is the real number zero. |
| [Labels](ArithmeticTensor/Labels.lean) | `relabelEquiv`, `labelEquiv_basis` | Coalgebra maps correspond to functions, and isomorphisms induce bijections. |
| [Regular](ArithmeticTensor/Regular.lean) | `commutesWithRight_iff` | A coalgebra map commuting with right translations is a unique left translation. |
| [Transport](ArithmeticTensor/Transport.lean) | `translatedFiberEquiv`, `regularTransportEquiv`, `regularTransportEquiv_comp` | For a group acting on a T₀ space, preservation of the prescribed open subspaces recovers the target. Composition agrees with multiplication. |
| [Adele](ArithmeticTensor/Adele.lean) | `adeleTransportEquiv`, `adele_stabilizer_zero`, `adele_stabilizer_of_ne_zero` | The action of field units on the full adèle ring of a number field has full stabilizer at zero and trivial stabilizer elsewhere. |
| [Idele](ArithmeticTensor/Idele.lean) | `ideleEquivalence`, `principalIdeleIso`, `ideleClassAction_injective`, `ideleFunctor_iso_iff` | Two idèles give naturally isomorphic symmetries of the action groupoid exactly when they give the same idèle class. |

## First milestone — recover a set from its free coalgebra

For an arbitrary type `ι` and a nontrivial commutative semiring `R` without
zero divisors, take the free semimodule `ι →₀ R` of finitely supported
functions. Write `e i = Finsupp.single i 1`. Use Mathlib's existing coalgebra
with `Δ (e i) = e i ⊗ e i` and `ε (e i) = 1`. Prove the following statements.

1. For distinct indices `i` and `j`, the coordinate functional extracting
   `(i,j)` on the tensor square vanishes on `Δ v`.
2. For a group-like `v` this gives `v i * v j = 0`. The counit rules out the
   zero vector. Choose a nonzero coordinate, deduce that all others vanish,
   then use the counit again to identify its value as one.
3. Prove the converse and uniqueness. Bundle the result as an equivalence
   `ι ≃ GroupLike R (ι →₀ R)`. No finiteness, decidable equality, additive
   inverses, or group structure on the index type should appear as assumptions.
4. Instantiate the theorem for the real max-plus semiring. The additive zero
   is minus infinity and the multiplicative unit is the finite real zero.
   Check both operations explicitly to guard against reversing the order.
5. Use preservation of group-like elements to recover the bijection of basis
   labels induced by a coalgebra isomorphism. For the regular group action,
   show that commuting with right translations forces a left translation.

This is the algebraic step in the proof on page 3. Recovering the target of a
multiplication arrow also uses the subspaces indexed by open sets.

## Toolchain and dependencies

Pin Lean and Lake to `leanprover/lean4:v4.37.1` and
[Mathlib v4.37.1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf)
at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Mathlib is the sole direct
Lake dependency. Track `lean-toolchain`, `lakefile.toml` and the resolved
`lake-manifest.json`. Keep downloads and build products under ignored `.lake/`.
The module names below are relative to `Mathlib` and include transitive imports.

| Construction | Mathlib modules | What to reuse |
| --- | --- | --- |
| Free coalgebra | `RingTheory.Coalgebra.Basic`, `RingTheory.Coalgebra.GroupLike` | `Finsupp.instCoalgebra`, `comul_single`, `counit_single`, `IsGroupLikeElem`, `GroupLike` |
| Tensor coordinates | `LinearAlgebra.TensorProduct.Map`, `LinearAlgebra.TensorProduct.Associator` | Tensor products of coordinate projections and the scalar unitor |
| Tropical scalars | `Algebra.Tropical.Basic`, `Basic.Real.Basic` | `MaxTropical`, `WithBot`, real ordered addition. Supply missing max-plus instances locally. |
| Transport | `RingTheory.Coalgebra.Equiv`, `RingTheory.Coalgebra.Hom` | Coalgebra equivalences and preservation of group-like elements |
| Open subspaces | `LinearAlgebra.Finsupp.Supported`, `Topology.Separation.Basic` | Supported submodules, their free bases and the T₀ separation criterion |
| Function field places | `NumberTheory.FunctionField`, `Analysis.AbsoluteValue.Equivalence`, `Analysis.Normed.Field.Ultra`, `RingTheory.Valuation.IsTrivialOn` | Finite degree over a transcendental parameter, weak approximation and the degree test at a pole |
| Extension of places | `Analysis.Normed.Unbundled.SpectralNorm`, `FieldTheory.IsAlgClosed.AlgebraicClosure`, `Data.Int.WithZero`, `FieldTheory.RatFunc.AsPolynomial` | Extend absolute values, realize the degree and $X$-adic valuations over the reals |
| Function field adèles | `Topology.Algebra.RestrictedProduct.TopologicalSpace`, `Topology.IsLocalHomeomorph`, `Algebra.Field.ZMod` | All-place restricted product, étale charts and the $\mathbb F_2(X)$ tests |
| Complex crossed product | `Analysis.CStarAlgebra.ContinuousMap`, `Analysis.CStarAlgebra.ContinuousLinearMap`, `Analysis.CStarAlgebra.Hom`, `Analysis.CStarAlgebra.lpSpace` | Complex functions vanishing at infinity, operator algebras, contractive star homomorphisms and the bounded product |
| Full and reduced norms | `Algebra.Group.Pointwise.Finset.Basic`, `Analysis.SpecificLimits.Normed` | Pointwise products of finite supports and decay of a polynomial times a geometric sequence |
| Covariant representations | `Analysis.InnerProductSpace.l2Space`, `Analysis.Normed.Operator.Extend`, `CategoryTheory.EqToHom` | Regular representations, extension of isometries and the categorical correspondence |
| Compactness and separation | `NumberTheory.NumberField.InfiniteAdeleRing`, `NumberTheory.NumberField.Completion.FinitePlace`, `Topology.Algebra.Group.Compact`, `Topology.UrysohnsLemma` | Compact local neighborhoods, local compactness and compactly supported functions |
| Tensor descent and mixed powers | `Topology.Germ`, `LinearAlgebra.TensorProduct.Map`, `LinearAlgebra.TensorProduct.Lift`, `Topology.Algebra.RestrictedProduct.TopologicalSpace` | Local representatives, diagonal transport, contraction and the single-coordinate test at zero |
| Finite local frames | `CategoryTheory.ObjectProperty.FullSubcategory`, `Topology.Germ` | Full subcategory and determination of a scalar section by its values |
| Idèle symmetries | `NumberTheory.NumberField.AdeleRing`, `CategoryTheory.Monoidal.End`, `CategoryTheory.Monoidal.Skeleton`, `GroupTheory.QuotientGroup.Basic` | Principal subgroup, composition of endofunctors, isomorphism classes and quotient maps |
| Equivariant sheaves | `Topology.Germ`, `Topology.Algebra.ConstMulAction`, `Topology.Algebra.Ring.Basic`, `Topology.Sets.Opens` | Scalar germs, evaluation, and open translates |
| Evaluated fibers | `Algebra.Category.ModuleCat.Semi`, `LinearAlgebra.TensorProduct.Lift`, `LinearAlgebra.Finsupp.LinearCombination` | Semimodules, base change and extension from a free basis |
| Symmetric tensor structure | `Algebra.Category.ModuleCat.Monoidal.Symmetric`, `CategoryTheory.Monoidal.NaturalTransformation` | Stalkwise coherence and monoidal naturality |
| General points | `CategoryTheory.Sites.Point.Skyscraper`, `CategoryTheory.Sites.Limits`, `CategoryTheory.Limits.Preserves.Finite`, `CategoryTheory.Limits.Types.Products` | The geometric adjunction, finite limits and product comparison |
| Direct images | `Algebra.Module.TransferInstance`, `Algebra.Ring.TransferInstance` | Transport algebra along the adjunction on sections and along the equivalence with functions |
| Arithmetic Site | `CategoryTheory.SingleObj`, `CategoryTheory.Sites.Point.Category`, `Data.PNat.Basic` | Positive integer action, category of elements and site point morphisms |
| Scaling Site | `Topology.Instances.NNReal.Lemmas`, `Topology.Sets.Opens`, `CategoryTheory.Sums.Basic`, `CategoryTheory.Core`, `CategoryTheory.Sites.LeftExact` | Dilation continuity, open covers, the two summands and left exact sheafification |
| Scaling Site scalar stalks | `Topology.Germ`, `Order.Filter.Germ.Basic`, `Algebra.Order.Monoid.Prod`, `Tactic.Ring` | Germ equality, evaluation, one-sided restrictions and the lexicographic ordered group |
| Geometric inverse images | `CategoryTheory.Limits.Preserves.Shapes.Equalizers`, `CategoryTheory.Limits.Types.Equalizers` | Lifting equalities to a common refinement |
| Rational coordinates and prime example | `RingTheory.Coprime.Lemmas`, `Data.Nat.Prime.Basic`, `Tactic.Ring` | Reduced fractions, Bézout coefficients and divisors of prime powers |
| Rank-one subgroups | `Algebra.Order.Field.Rat`, `Algebra.Order.Monoid.Submonoid`, `Algebra.Group.End` | Rational denominators, subgroup orders and additive automorphisms |
| Max-plus topology | `Analysis.SpecialFunctions.Log.Basic`, `Topology.Order.Lattice` | Order isomorphism with the nonnegative reals |
| Finite free systems | `LinearAlgebra.Matrix.Kronecker`, `LinearAlgebra.Matrix.ToLin`, `CategoryTheory.Equivalence`, `CategoryTheory.Monoidal.Braided.Basic` | Matrix base change, semilinear operators, tensor products and functor coherence |
| Character decomposition and duals | `GroupTheory.OrderOfElement`, `Topology.Algebra.Category.ProfiniteGrp.Completion`, `Tactic.LinearCombination` | Finite exponents, compatible regular quotients and cocycle identities |
| Finite adèles and local tests | `RingTheory.DedekindDomain.FiniteAdeleRing`, `RingTheory.DedekindDomain.AdicValuation.Valuation`, `RingTheory.DedekindDomain.AdicValuation.Completion`, `Order.SuccPred.Archimedean` | Local valuation bounds, integral completions, clearing denominators and greatest exponents |
| Rational double quotient | `NumberTheory.NumberField.AdeleRing`, `NumberTheory.NumberField.Completion.InfinitePlace`, `GroupTheory.GroupAction.Defs`, `CategoryTheory.Skeletal` | Real coordinate, product action, orbit sets and isomorphism classes |
| Single-place tensor | `NumberTheory.NumberField.Completion.FinitePlace`, `NumberTheory.NumberField.Completion.InfinitePlace`, `Topology.Algebra.RestrictedProduct.TopologicalSpace` | Local norms, principal embeddings and continuous projection |
| Local tensor stabilizers | `LinearAlgebra.TensorProduct.Tower`, `LinearAlgebra.TensorProduct.Map` | Scalar extension of linear equivalences and distribution over tensor products |

### Relationship to constantterm/gln

The [idèle definitions in `GaussianFoundations.Ideles`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L13769-L13829)
use Mathlib's `IdeleGroup.unitEmbedding` for the diagonal and
`IdeleClassGroup (𝓞 K) K` for the quotient. The number field implementation
uses these types. Both specializations use the same `QuotientGroup.lift`
construction. The homomorphism sends an idèle to the natural isomorphism
class of its multiplication functor.
Evaluating a natural isomorphism to the identity at the adèle $1$ proves
that the kernel is exactly the principal subgroup. This gives a faithful
action up to natural isomorphism, retaining the object $0$ and its stabilizer.

The inspected revision of `gln` uses
[Lean 4.34.1](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/lean-toolchain)
and [Mathlib `d13f23b`](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/lakefile.toml#L5-L8).
It serves as a reference. All proofs here compile against the single Mathlib
pin above without importing any challenge statements or adding a second
toolchain.

## Further milestones

The action, semimodule sheaf and reconstruction milestones 2–4 are complete
for number fields on the full quotient. The proof uses an étale model for
topological group actions. Milestone 4b proves the comparison for
arbitrary semiringed topoi on page 5. Milestone 5a covers the Arithmetic
Site point classification, Frobenius action, scalar stalk and tensor
stabilizers, including the prime example. Milestone 5b covers the
Scaling Site, all geometric points and their morphisms, the structure
semiring, points over the tropical base and evaluated tensor automorphisms.
Milestone 5c proves both Scaling Site stalk presentations, their
naturality and their characters.

Milestone 6 proves the chosen-basis equivalences and the two abstract
tensor duals on pages 6–7. The proof uses idempotent addition directly.
Mathlib's finite-group theorem in `RepresentationTheory.Tannaka` assumes
an integral domain. The implementation keeps the chosen global frames
explicit and allows arbitrary changes of frame as isomorphisms.

Milestone 7 proves the single-place example on page 8 for number fields.
It constructs the stabilizer and comparison for finite tensor products
and arbitrary families of marked tensors in the equivariant sheaf category.

Milestone 8 identifies the isomorphism classes of tropical points on both
sites with the rational adèle double quotient on page 1. It includes the
finite unit action and zero coordinates at any set of places.

Milestone 9 extends the page 2–3 reconstruction and idèle class action to
global function fields on the full restricted product. It includes the
topology on recovered arrows and the local frame argument for joint
faithfulness.

Milestone 10 constructs the full complex crossed product on page 2 for
number fields and global function fields. It proves the integrated-form
correspondence, the equivalence of nondegenerate representation categories
and noncommutativity of the adèle algebra.

Milestone 11 identifies the full and reduced crossed products on page 2
for both families of global fields. It proves that the regular representations
are jointly faithful and that integration gives an equivalence with the
nondegenerate representations of the reduced algebra.

Milestone 12 characterizes descent on page 2 over both families of global
fields. It covers arbitrary tensor words on stalks, continuity in finite
local frames, dual transport and mixed powers. The two obstructions at
the origin separate continuity from equivariance.

## Verification

From the repository root with Elan installed, fetch the compiled imports,
build the library, then run the regression tests.

```sh
lake exe cache get Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric Mathlib.Algebra.Category.ModuleCat.Semi \
    Mathlib.Algebra.Tropical.Basic Mathlib.Analysis.SpecialFunctions.Log.Basic \
    Mathlib.Analysis.CStarAlgebra.ContinuousMap Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap \
    Mathlib.Analysis.CStarAlgebra.Hom Mathlib.Analysis.CStarAlgebra.lpSpace \
    Mathlib.Algebra.Group.Pointwise.Finset.Basic Mathlib.Analysis.SpecificLimits.Normed \
    Mathlib.Analysis.InnerProductSpace.l2Space Mathlib.Analysis.Normed.Operator.Extend \
    Mathlib.NumberTheory.NumberField.InfiniteAdeleRing Mathlib.NumberTheory.NumberField.Completion.FinitePlace \
    Mathlib.Topology.UrysohnsLemma Mathlib.Topology.Algebra.Group.Compact Mathlib.CategoryTheory.EqToHom \
    Mathlib.Basic.Real.Basic Mathlib.CategoryTheory.Action \
    Mathlib.CategoryTheory.Monoidal.End Mathlib.CategoryTheory.Monoidal.NaturalTransformation \
    Mathlib.CategoryTheory.SingleObj Mathlib.CategoryTheory.Sites.Point.Category Mathlib.Data.PNat.Basic \
    Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers Mathlib.CategoryTheory.Limits.Types.Equalizers \
    Mathlib.Algebra.Ring.Subsemiring.Basic Mathlib.RingTheory.Coprime.Lemmas Mathlib.Data.Nat.Prime.Basic \
    Mathlib.Tactic.Ring Mathlib.CategoryTheory.Sums.Basic Mathlib.CategoryTheory.Sites.LeftExact \
    Mathlib.Topology.Instances.NNReal.Lemmas Mathlib.CategoryTheory.Core \
    Mathlib.CategoryTheory.Sites.Point.Skyscraper Mathlib.CategoryTheory.Sites.Limits \
    Mathlib.CategoryTheory.Limits.Preserves.Finite Mathlib.CategoryTheory.Limits.Types.Products \
    Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal \
    Mathlib.Algebra.Order.Field.Rat Mathlib.Algebra.Order.Monoid.Submonoid \
    Mathlib.Algebra.Order.Monoid.Prod Mathlib.Order.Filter.Germ.Basic \
    Mathlib.Algebra.Group.End Mathlib.Algebra.Group.Subgroup.Basic Mathlib.Algebra.Order.Hom.Monoid \
    Mathlib.Algebra.Module.TransferInstance Mathlib.Algebra.Ring.TransferInstance \
    Mathlib.CategoryTheory.Monoidal.Skeleton Mathlib.CategoryTheory.Skeletal Mathlib.GroupTheory.GroupAction.Basic \
    Mathlib.LinearAlgebra.Finsupp.LinearCombination Mathlib.LinearAlgebra.Finsupp.Supported \
    Mathlib.LinearAlgebra.TensorProduct.Lift Mathlib.LinearAlgebra.TensorProduct.Tower \
    Mathlib.NumberTheory.NumberField.AdeleRing Mathlib.NumberTheory.FunctionField \
    Mathlib.Analysis.AbsoluteValue.Equivalence Mathlib.Analysis.Normed.Field.Ultra \
    Mathlib.Analysis.Normed.Unbundled.SpectralNorm Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure \
    Mathlib.RingTheory.Valuation.IsTrivialOn Mathlib.Data.Int.WithZero Mathlib.FieldTheory.RatFunc.AsPolynomial \
    Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace Mathlib.Topology.IsLocalHomeomorph \
    Mathlib.CategoryTheory.ObjectProperty.FullSubcategory Mathlib.Algebra.Field.ZMod \
    Mathlib.Algebra.Algebra.Basic Mathlib.GroupTheory.QuotientGroup.Basic \
    Mathlib.RingTheory.Coalgebra.GroupLike Mathlib.Topology.Algebra.ConstMulAction \
    Mathlib.Topology.Algebra.Ring.Basic Mathlib.Topology.Germ \
    Mathlib.Topology.Order.Lattice Mathlib.Topology.Separation.Basic \
    Mathlib.Topology.Sets.Opens Mathlib.LinearAlgebra.Matrix.Kronecker \
    Mathlib.LinearAlgebra.Matrix.ToLin Mathlib.CategoryTheory.Equivalence \
    Mathlib.CategoryTheory.Monoidal.Braided.Basic Mathlib.GroupTheory.OrderOfElement \
    Mathlib.Tactic.LinearCombination Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
lake build
lake test
```

[ArithmeticTensorTest.lean](ArithmeticTensorTest.lean) checks both tropical
operations and identities, empty and infinite index types, a wrong weight,
two distinct labels, and the order of the regular action. It also checks
the symmetric monoidal instances, transport via Mathlib monoidal naturality,
and the absence of an isomorphism from zero to a nonzero adèle. For page 5 it
checks the small-site theorem, the action on germs, and the Mathlib monoidal
interface. Over the topos of sets it proves that two evaluations are tensor
isomorphic exactly when their characters agree. For the Arithmetic Site
it checks both point conventions, the negative integer germ, the character
condition, and the reciprocal multiplier at exponent $-1$.
For the Scaling Site it checks the empty cover, the two fiber formulas,
all three classifications, morphisms between points, uniqueness and
noninjectivity of evaluation, and the tensor automorphism groups.
The stalk tests also cover signed slopes, equal-value maxima at both
kinds of point, maps of ordered groups, projection and tropical zero.
Finite free tests include the empty basis, singular and invertible matrices,
the reduction of the diagonal gauge, sheaf descent in a global frame,
both symmetric monoidal functors, the
rank-one examples, both dual groups and the ordinary rational action.
Page 8 tests use both kinds of place, the zero and unit adèles, a
nonextendible translation, a change of scalars, a repeated factor and
the simultaneous stabilizer of the sections at all places.
Page 1 tests cover the two bijections, the zero and unit classes, a sign
change at infinity, and the distinction between the double quotient
and the full adèle fibers under multiplication by integral units.
The function field tests instantiate the reconstruction theorem over
$\mathbb F_2(X)$, check symmetric monoidal fibers, inverses and principal idèles,
and detect the places above infinity by evaluating local sections on a
nonzero nonunit. They also check the joint faithfulness statement and
failure of single evaluation on finite locally free objects.
The analytic tests check the covariance convention, twisted product and
adjoint, integration and recovery, intertwiners and coefficient extraction
at the fixed origin. Over $\mathbb Q$ and $\mathbb F_2(X)$ they check the
isometric full-to-reduced equivalence, the regular norm formula, faithfulness
of the identity coefficient on star squares, and the representation
equivalences. The tests also cover the generator formula and inverse map.
The descent tests cover the scalar unit, a tensor square, inverse-transpose
transport, the identity as a mixed tensor, continuity of evaluated
endomorphisms and transport by tensor isomorphisms. They check the place
section and both obstructions at zero over number fields and function fields.
The suite prints the axioms of the central results and rejects any axiom outside `propext`,
`Classical.choice` and `Quot.sound` for the listed declarations.
