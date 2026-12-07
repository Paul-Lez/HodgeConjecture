/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import HodgeConjecture.Mathlib.Algebra.Homology.Notation

public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SupportedInjectiveModel
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.SmoothSupportPurity
public import Other.AlgebraicGeometry.Cycle.Component.SupportSectionRestrictionIso
public import Other.AlgebraicGeometry.Cycle.FundamentalClass

/-!
# The cycle component class in the supported injective model

The divisor–Chern comparison computes supported classes in a concrete model: the global sections
of the `Z(ℂ)`-supported part of an injective resolution of `ℚ`. This file defines the class of a
cycle component in this model, and shows that it is the image of the Ext class
`cycleComponentSupportedInjectiveClass`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.ComplexPoint

variable (X : Over (Spec ↧ℂ))
  [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable (x : X.left) {p : ℕ} (hx : Order.coheight x = p)

/-- `H^{2p}_{Z(ℂ)}(X(ℂ); ℚ)`, with `Z` the subvariety with generic point `x`, computed from global
sections of the `Z(ℂ)`-supported part of the chosen injective resolution of `ℚ`. -/
abbrev CycleComponentSupportedInjectiveCohomology (p : ℕ) : AddCommGrpCat :=
  (((TopCat.Sheaf.supportEvaluation (TopCat.of (ComplexPoint X)) ⊤).mapHomologicalComplex
    ℤᵘᵖ).obj (complexSupportInjectiveComplex X (cycleComponentAnalyticClosedSupport X x))).homology
    (2 * (p : ℤ))

/-- Restriction from `X(ℂ)` to `U = X(ℂ) \ Z_sing(ℂ)` in the supported injective model, as an
isomorphism in degree `2p`. -/
def cycleComponentSupportInjectiveExtensionIso :
    CycleComponentSupportedInjectiveCohomology X x p ≅
      (((TopCat.Sheaf.supportEvaluation (TopCat.of (ComplexPoint X))
        (cycleComponentSmoothSupportAmbientOpen X x)).mapHomologicalComplex ℤᵘᵖ).obj
        (complexSupportInjectiveComplex X (cycleComponentAnalyticClosedSupport X x))).homology
          (2 * (p : ℤ)) :=
  have := cycleComponentSupportSectionRestriction_homology_isIso X x hx
  asIso (HomologicalComplex.homologyMap (cycleComponentSupportSectionRestriction X x)
    (2 * (p : ℤ)))

/-- In the supported injective model, `H^{2p}_{Z(ℂ)}(X(ℂ); ℚ) ≅ Γ(U, 𝓗^{2p}_{Z(ℂ)})`: restrict a
supported class to `U = X(ℂ) \ Z_sing(ℂ)` and take its local relative classes. -/
def cycleComponentInjectiveNormalizationIso :
    CycleComponentSupportedInjectiveCohomology X x p ≅ CycleComponentSmoothCoclassSections X x p :=
  have he : ((2 * p : ℕ) : ℤ) = 2 * (p : ℤ) := by omega
  cycleComponentSupportInjectiveExtensionIso X x hx ≪≫
    cycleComponentSmoothSupportLowestSectionCohomologyComplexIso X x hx ≪≫
      (he ▸ (TopCat.Sheaf.supportEvaluation (TopCat.of (ComplexPoint X))
        (cycleComponentSmoothSupportAmbientOpen X x)).mapIso
          (complexSupportInjectiveCohomologySheafIsoRelative X
            (cycleComponentAnalyticClosedSupport X x) (2 * p)))

/-- The forward map of `cycleComponentInjectiveNormalizationIso`: restriction, the lowest-degree
comparison, then the comparison of cohomology sheaves. -/
theorem cycleComponentInjectiveNormalizationIso_hom :
    (cycleComponentInjectiveNormalizationIso X x hx).hom =
      HomologicalComplex.homologyMap (cycleComponentSupportSectionRestriction X x)
        (2 * (p : ℤ)) ≫
      (cycleComponentSmoothSupportLowestSectionCohomologyComplexIso X x hx).hom ≫
      (complexSupportInjectiveCohomologySheafIsoRelative X
        (cycleComponentAnalyticClosedSupport X x) (2 * p)).hom.hom.app
          (op (cycleComponentSmoothSupportAmbientOpen X x)) := rfl

/-- The injective-model class of the cycle component: its local classes along the smooth locus
of `Z` evaluate to `1` on the complex orientation classes of the normal spaces. -/
def cycleComponentInjectiveModelClass : CycleComponentSupportedInjectiveCohomology X x p :=
  (cycleComponentInjectiveNormalizationIso X x hx).inv.hom
    (cycleComponentSmoothSupportCoclassSection X x hx)

/-- The injective-model class is normalized exactly by the oriented coclass section. -/
@[simp]
theorem cycleComponentInjectiveModelClass_normalization :
    (cycleComponentInjectiveNormalizationIso X x hx).hom
      (cycleComponentInjectiveModelClass X x hx) =
    cycleComponentSmoothSupportCoclassSection X x hx :=
  AddEquiv.apply_symm_apply
    (cycleComponentInjectiveNormalizationIso X x hx).addCommGroupIsoToAddEquiv _

/-- The normalization determines the injective-model class. -/
theorem cycleComponentInjectiveModelClass_unique
    (a : CycleComponentSupportedInjectiveCohomology X x p)
    (ha : (cycleComponentInjectiveNormalizationIso X x hx).hom a =
      cycleComponentSmoothSupportCoclassSection X x hx) :
    a = cycleComponentInjectiveModelClass X x hx :=
  (cycleComponentInjectiveNormalizationIso X x hx).addCommGroupIsoToAddEquiv.injective
    (ha.trans (cycleComponentInjectiveModelClass_normalization X x hx).symm)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The Ext-supported class of the statement is the injective-model class, under the comparison
of Ext with the supported injective model. -/
theorem rationalSupportAddEquivSupportedInjectiveHomology_cycleComponentSupportedInjectiveClass :
    rationalSupportAddEquivSupportedInjectiveHomology X (cycleComponentAnalyticClosedSupport X x)
        (2 * p) (cycleComponentSupportedInjectiveClass X x hx) =
      cycleComponentInjectiveModelClass X x hx := by
  apply cycleComponentInjectiveModelClass_unique X x hx
  rw [cycleComponentInjectiveNormalizationIso_hom]
  exact (cycleComponentSupportedClassNormalizationIso_apply X x hx _).symm.trans
    (cycleComponentSupportedInjectiveClass_normalization X x hx)

end AlgebraicGeometry.ComplexPoint
