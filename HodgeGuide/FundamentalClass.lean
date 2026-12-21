/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VersoManual
import HodgeConjecture.Mathlib.CategoryTheory.Sites.SheafCohomology.Pair
import Other.AlgebraicGeometry.Hodge.CodimensionZeroNonvanishing
import Other.AlgebraicGeometry.Cycle.Component.SupportedPurity
import Other.AlgebraicGeometry.Cycle.Component.SmoothSupportCoclassSection
import Other.AlgebraicGeometry.Cycle.FundamentalClass
import Other.AlgebraicGeometry.Cycle.SmoothPair.StalkPurity
import Other.LinearAlgebra.HodgeStructure

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 0

#doc (Manual) "The class of a subvariety" =>
%%%
tag := "class-of-a-subvariety"
%%%

```lean -show
open AlgebraicGeometry CategoryTheory ComplexPoint Order TopologicalSpace
noncomputable section
open CategoryTheory.Limits Opposite AlgebraicTopology.Singular
variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  (d p : ℕ) (x : X.left) (hx : coheight x = p) (n : ℤ)
```

# The class to be constructed

Let $`X` be smooth of complex dimension $`d`, and let $`Z\subseteq X` be an irreducible closed
subvariety of codimension $`p`, with smooth locus $`Z_{\mathrm{reg}}` and singular locus
$`Z_{\mathrm{sing}}`.

Two distinct objects are called "cohomology with support" in this chapter, and the construction
moves from one to the other, so they are worth separating before anything else.

* The **group** $`H^n_Z(X;\mathbb Q)`, the cohomology of $`X(\mathbb C)` with support in
  $`Z(\mathbb C)`, built in {ref "cycles"}[Cycles and cohomology with support]. It is a single
  abelian group, and it is where the finished class lives. The same notation with an open
  $`U\subseteq X(\mathbb C)` in place of $`X` means the cohomology of $`U` with support in
  $`Z\cap U`.
* The **sheaf** $`\mathcal H^n_Z` on $`X(\mathbb C)`, the sheafification of the presheaf
  $`V\mapsto H^n(V,V\setminus Z;\mathbb Q)`. Relative cohomology is not a sheaf, so the
  sheafification is not a formality: a section of $`\mathcal H^n_Z` need not come from a single
  relative class. The sheaf is used through its sections $`\Gamma(U,\mathcal H^n_Z)` over an open
  $`U`, and through its stalks, which record the local picture at a point.

A section of the sheaf is not a class in the group, and the two are related only by a comparison
that must be proved. Step 1 builds a section, Step 2 proves the comparison and applies it, and
Step 3 forgets the support.

Near a point of $`Z_{\mathrm{reg}}`, holomorphic coordinates identify the pair $`(X,Z)` with
$`(\mathbb C^d,\mathbb C^{d-p})`. For a smooth closed immersion of complex codimension $`p`,
the relative cohomology stalk vanishes off the image and in degrees other than $`2p`.
At each point of the image the degree-$`2p` stalk is additively isomorphic to $`\mathbb Q`.
The isomorphism sends $`1` to the germ of the section constructed in Step 1.

```lean
#check smoothClosedSupportStalkEquiv
#check smoothClosedSupportStalkEquiv_one
#check smoothClosedSupportStalk_nontrivial_iff
```

The proof computes relative cohomology on a cofinal family of normal neighborhoods.
This calculates the stalks for the smooth closed immersion used in Step 1.
Step 2 uses connectedness to compute the global group $`H^{2p}_Z(X;\mathbb Q)`.

Local homology fixes the normalization, and it enters at one precise place. The generator of a
chart is *defined* as the unique relative cohomology class pairing to one with the local
fundamental homology class of that chart, carried across the universal-coefficient equivalence.
The modules under `AlgebraicTopology/LocalHomology/` are therefore in the statement's dependency
cone. What the construction does avoid is a duality theorem: the class is
assembled in cohomology with support throughout and never obtained as the dual of a homology
class of $`Z`. `Other/` builds a Borel–Moore homology of the pair $`Z\subset X` and the duality
identifying the two, but the statement does not pass through it. Goresky,
[§8.11](https://www.math.ias.edu/~goresky/pdf/all.pdf#page=37), gives the topological picture of a
fundamental class this normalizes. Lee's
[Proposition 1.49](https://sites.math.washington.edu/~lee/Books/ICM/gsm-244-prev.pdf#page=32)
shows that a complex manifold carries a canonical orientation.

# Step 1: the class on the smooth locus

The smooth locus $`Z_{\mathrm{reg}}` is closed in the open set $`X\setminus Z_{\mathrm{sing}}`,
where it is a smooth closed immersion of relative dimension $`d-p`. Its codimension is recovered
as $`d-(d-p)=p`, which uses $`p\le d`, a consequence of smoothness; this is what makes the
natural-number subtraction in the types exact.

Each normal chart carries a relative cohomology class in degree $`2p`, the generator that the
orientation singles out. These classes agree where charts overlap, so their images in
$`\mathcal H^{2p}_Z` glue. What Step 1 delivers is therefore a section

$$`\Gamma\bigl(X(\mathbb C)\setminus Z_{\mathrm{sing}}(\mathbb C),\ \mathcal H^{2p}_Z\bigr),`

and not yet an element of any cohomology group. This is why the types below are sections of a
sheaf — {name}`supportRelativeCohomologySheaf` applied to an open — and not cohomology groups.

```lean -show
namespace Guide.Subvariety.D1
```
```lean
def cycleComponentSmoothClosedLiftCoclassSection (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (x : X.left) {p : ℕ}
    (hx : coheight x = p) :
    (supportRelativeCohomologySheaf
      (TopCat.of (ComplexPoint (cycleComponentSmoothLocusAmbientOpenOver X x)))
      (Set.range (Point.map (cycleComponentSmoothLocusClosedLiftOver X x)))
      (2 * p)).obj.obj (op ⊤) :=
  letI := cycleComponentSmoothLocusOver_hom_smoothOfRelativeDimension X x hx
  have hdeg := cycleComponentSmoothClosedLift_codimension X x hx
  hdeg ▸ smoothClosedSupportCoclassSection
    (cycleComponentSmoothLocusAmbientOpenOver X x)
    (cycleComponentSmoothLocusOver X x)
    (cycleComponentSmoothLocusClosedLiftOver X x) (dim X.left - p) (dim X.left)
```
```lean -show
end Guide.Subvariety.D1
example : @Guide.Subvariety.D1.cycleComponentSmoothClosedLiftCoclassSection = @AlgebraicGeometry.ComplexPoint.cycleComponentSmoothClosedLiftCoclassSection := rfl
```
```lean -show
namespace Guide.Subvariety.D2
```
```lean
def cycleComponentSmoothSupportCoclassSection (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (x : X.left) {p : ℕ}
    (hx : coheight x = p) :
    (supportRelativeCohomologySheaf (TopCat.of (ComplexPoint X))
      (cycleComponentSupport X x) (2 * p)).obj.obj
      (op (cycleComponentSmoothSupportAmbientOpen X x)) :=
  supportRelativeCohomologySectionOnOpen (cycleComponentSmoothClosedLiftAmbientMap X x)
    (cycleComponentSmoothClosedLiftAmbientMap_isOpenEmbedding X x)
    (cycleComponentSupport X x)
    (Set.range (Point.map (cycleComponentSmoothLocusClosedLiftOver X x)))
    (cycleComponentSmoothClosedLiftAmbientMap_support X x)
    (2 * p) (cycleComponentSmoothSupportAmbientOpen X x)
    (cycleComponentSmoothClosedLiftAmbientMap_imageOpen X x)
    (cycleComponentSmoothClosedLiftCoclassSection X x hx)
```
```lean -show
end Guide.Subvariety.D2
example : @Guide.Subvariety.D2.cycleComponentSmoothSupportCoclassSection = @AlgebraicGeometry.ComplexPoint.cycleComponentSmoothSupportCoclassSection := rfl
```

```lean
#check cycleComponentSmoothSupportCoclassSection_restrict
```

The restriction theorem says that on each chart the glued section is the class of that chart,
exactly and not merely up to a nonzero rational multiple.

This section is nonzero whenever the smooth support has a complex point. Every neighborhood of
that point contains a smaller normal chart, where the coclass evaluates to one on the normal
class. It therefore stays nonzero under restriction to any neighborhood of that point, giving a
nonzero germ and hence a nonzero glued section.

```lean
#check smoothClosedSupportCoclassSection_ne_zero
```

The smooth locus of a component always has a complex point, so this applies to every component,
in every codimension: the normalization does not silently produce zero anywhere.

```lean
#check cycleComponentSmoothSupportCoclassSection_ne_zero
```

Whether the resulting class in *ordinary* cohomology is nonzero is a different question, because
forgetting support may kill it. That step is settled only for the generic point, at the end of
this chapter. For the remaining question, see
{ref "what-is-proved"}[What the repository proves about the statement].

# Step 2: from sections on the smooth locus to a global class

Write $`U=X(\mathbb C)\setminus Z_{\mathrm{sing}}(\mathbb C)`. Step 1 gave a section of
$`\mathcal H^{2p}_Z` over $`U`; the statement needs an element of $`H^{2p}_Z(X;\mathbb Q)`. The
two are identified by a composite of two isomorphisms, each for its own reason:

$$`H^{2p}_Z(X;\mathbb Q)
   \;\xrightarrow{\ \sim\ }\;H^{2p}_Z(U;\mathbb Q)
   \;\xrightarrow{\ \sim\ }\;\Gamma(U,\mathcal H^{2p}_Z).`

The first is restriction to $`U`, and it is what removes the singular locus from the problem.
$`Z_{\mathrm{sing}}` has a finite filtration by closed subsets whose successive differences are
smooth, each of codimension at least $`p+1` in $`X`, so cohomology supported on
$`Z_{\mathrm{sing}}` vanishes in degrees below $`2(p+1)`, in particular in $`2p` and $`2p+1`. The
long exact sequence of the nested supports $`Z_{\mathrm{sing}}\subseteq Z` then has zeros on both
sides of the restriction map.

```lean
#check cycleComponentSingularBoundaryRelH_isZero_of_lt
```

The second passes from supported Ext to a group of sections. The flasque bridge, smooth-locus
purity, and the supported cohomology-sheaf comparison supply this step. On $`U`, support purity
puts the relevant cohomology in degree $`2p`, so the lowest-degree section calculation has no
lower-degree correction.

```lean
#check cycleComponentSmoothSupportCohomologySheaf_isZero_of_ne
```

The restriction isomorphism is available directly, and the definition below is the whole
composite, the normalization isomorphism
$`H^{2p}_Z(X;\mathbb Q)\cong\Gamma(U,\mathcal H^{2p}_Z)`. Its inverse extends a section on $`U`
uniquely across $`Z_{\mathrm{sing}}` to a class supported on all of $`Z`.

```lean
#check AlgebraicGeometry.ComplexPoint.cycleComponentSupportExtensionIso
```
```lean -show
namespace Guide.Subvariety.D4
```
```lean
def cycleComponentSupportedClassNormalizationIso (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (x : X.left) {p : ℕ}
    (hx : coheight x = p) :
    CycleComponentSupportedCohomology X x p ≃+
      CycleComponentSmoothCoclassSections X x p :=
  cycleComponentSupportExtensionIso X x hx |>.trans <|
    cycleComponentSmoothSupportLowestSectionCohomologyEquiv X x hx
```
```lean -show
end Guide.Subvariety.D4
example : @Guide.Subvariety.D4.cycleComponentSupportedClassNormalizationIso = @AlgebraicGeometry.ComplexPoint.cycleComponentSupportedClassNormalizationIso := rfl
```

```lean
#check cycleComponentSupportedInjectiveClass_unique
```

The two ends of that isomorphism have short names, which keep the distinction visible in later
signatures: {name}`CycleComponentSupportedCohomology` is the group $`H^{2p}_Z(X;\mathbb Q)`, and
{name}`CycleComponentSmoothCoclassSections` is the group of sections
$`\Gamma(U,\mathcal H^{2p}_Z)`. Despite the shared word "cohomology", they are objects of
different kinds. Applying the inverse normalization isomorphism to the section of Step 1 gives
the class of the component.

```lean
#check CycleComponentSupportedCohomology
#check CycleComponentSmoothCoclassSections
#check cycleComponentSupportedInjectiveClass_normalization
#check cycleComponentSupportedInjectiveClass_unique
```

```lean
example :
    CycleComponentSupportedCohomology X x p :=
  (cycleComponentSupportedClassNormalizationIso X x hx).symm.toAddMonoidHom
    (cycleComponentSmoothSupportCoclassSection X x hx)
```

The smooth locus of an integral component has connected complex points. On this locus,
each section has a rational coefficient relative to the normalized germ. The coefficient is
locally constant. Indeed, after clearing denominators, equality to a fixed rational number
is equality of two germs, which holds on an open set. Connectedness makes the coefficient
constant. Every rational coefficient occurs because multiplication by a positive integer
is bijective on all stalks and hence on global sections.

The normalization isomorphism therefore identifies the additive group
$`H^{2p}_Z(X;\mathbb Q)` with $`\mathbb Q`, even when $`Z` is singular.
The class constructed in this step corresponds to $`1`.

```lean
#check cycleComponentSupportedClassEquiv
#check cycleComponentSupportedClassEquiv_one
#check cycleComponentSupportedInjectiveClass_ne_zero
```

# Step 3: from support to ordinary cohomology

The extension is a class in supported Ext. Forgetting the support gives the class in ordinary
cohomology, which is the class the statement uses.

```lean -show
namespace Guide.Subvariety.D6
```
```lean
def cycleComponentSheafClass (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (x : X.left) {p : ℕ}
    (hx : coheight x = p) : H^(2 * p)(X; ℚ) :=
  forgetSupport ℚ X (cycleComponentAnalyticClosedSupport X x) (2 * p)
    (cycleComponentSupportedInjectiveClass X x hx)
```
```lean -show
end Guide.Subvariety.D6
example : @Guide.Subvariety.D6.cycleComponentSheafClass = @AlgebraicGeometry.ComplexPoint.cycleComponentSheafClass := rfl
```

```lean
#check cycleComponentSheafClass_eq_forgetSupport
```

Both definitions take only the variety, the generic point of the subvariety, and a proof that its
coheight is $`p`. No dimension is passed: the construction uses {lean}`dim X.left` internally.

For the generic point of $`X` itself, the support is all of $`X(\mathbb C)`, so forgetting support
is an isomorphism. The nonzero normalized section therefore gives a nonzero class in
$`H^0(X;\mathbb Q)` in every dimension, without assuming analytic connectedness.

```lean
#check cycleComponentSheafClass_genericPoint_ne_zero
```
```lean -show
example : cycleComponentSheafClass X (genericPoint X.left) (coheight_genericPoint_eq_zero X) ≠ 0 :=
  cycleComponentSheafClass_genericPoint_ne_zero X
```
