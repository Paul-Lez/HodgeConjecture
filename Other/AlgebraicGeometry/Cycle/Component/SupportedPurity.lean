/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.FundamentalClass
public import Other.AlgebraicGeometry.Cycle.SmoothPair.GlobalPurity
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalGeometry
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected

/-!
# The supported fundamental class of an integral component

Compute the group by restricting to the smooth locus. Its complex points are connected,
so one germ determines a section. The normalization isomorphism extends the section
uniquely across the singular locus.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Topology Opposite

namespace AlgebraicTopology.Singular

/-- An open embedding identifies global sections on the source with sections over the image.
The supports correspond under inverse image. -/
def supportRelativeCohomologySectionOnOpenEquiv {X Y : TopCat.{0}} (f : Y ⟶ X)
    (hf : IsOpenEmbedding f) (S : Set X) (B : Set Y) (hB : f ⁻¹' S = B) (n : ℕ)
    (U : Opens X) (hU : hf.functor.obj ⊤ = U) :
    (𝓗_[B]^n(Y; ℚ)).presheaf.obj (op ⊤) ≃+ (𝓗_[S]^n(X; ℚ)).presheaf.obj (op U) :=
  let e := supportRelativeCohomologySheafOpenIso f hf S B hB n
  let a := ((TopCat.Sheaf.forget AddCommGrpCat Y).mapIso e).app (op ⊤)
  let b := (𝓗_[S]^n(X; ℚ)).presheaf.mapIso (eqToIso hU.symm).op
  a.addCommGroupIsoToAddEquiv.trans b.addCommGroupIsoToAddEquiv

end AlgebraicTopology.Singular

namespace AlgebraicGeometry.ComplexPoint

open AlgebraicTopology.Singular

/-- The complex points of the smooth locus of an integral component are connected. -/
theorem cycleComponentSmoothLocusOver_connectedSpace (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (x : X.left) :
    ConnectedSpace (ComplexPoint (cycleComponentSmoothLocusOver X x)) := by
  let U := (cycleComponentι X.left x ≫ X.hom).smoothLocus
  let : IsNoetherian (cycleComponent X.left x) := cycleComponent_isNoetherian X x
  let : IsIntegral (cycleComponentSmoothLocusOver X x).left :=
    isIntegral_of_irreducibleSpace_of_isReduced U.toScheme
  let : QuasiSeparatedSpace (cycleComponentSmoothLocusOver X x).left := by
    change QuasiSeparatedSpace U.toScheme
    infer_instance
  let : Smooth (cycleComponentSmoothLocusOver X x).hom := by
    change Smooth ((U.ι ≫ cycleComponentι X.left x) ≫ X.hom)
    rw [Category.assoc]
    exact cycleComponent_smoothLocus_smooth X x
  exact connectedSpace (cycleComponentSmoothLocusOver X x)

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  (x : X.left) {p : ℕ} (hx : Order.coheight x = p)

/-- Sections for the closed lift correspond to sections on the complement of the
singular locus of the component. -/
def cycleComponentSmoothSectionEquiv :
    letI := cycleComponentSmoothLocusOver_hom_smoothOfRelativeDimension X x hx
    (smoothClosedSupportCoclassSheaf (cycleComponentSmoothLocusAmbientOpenOver X x)
      (cycleComponentSmoothLocusOver X x) (cycleComponentSmoothLocusClosedLiftOver X x)
      (dim X.left - p) (dim X.left)).presheaf.obj (op ⊤) ≃+
      CycleComponentSmoothCoclassSections X x p :=
  let F := fun a : ℕ =>
    (supportRelativeCohomologySheaf
      (TopCat.of (ComplexPoint (cycleComponentSmoothLocusAmbientOpenOver X x)))
      (Set.range (Point.map (cycleComponentSmoothLocusClosedLiftOver X x)))
      (2 * a)).presheaf.obj (op ⊤)
  let castDegree {a b : ℕ} (h : a = b) : F a ≃+ F b :=
    { toFun := fun t => h ▸ t
      invFun := fun t => h.symm ▸ t
      left_inv := by subst b; intro; rfl
      right_inv := by subst b; intro; rfl
      map_add' := by subst b; intros; rfl }
  (castDegree (cycleComponentSmoothClosedLift_codimension X x hx)).trans
    (supportRelativeCohomologySectionOnOpenEquiv (cycleComponentSmoothClosedLiftAmbientMap X x)
      (cycleComponentSmoothClosedLiftAmbientMap_isOpenEmbedding X x)
      (cycleComponentSupport X x) _ (cycleComponentSmoothClosedLiftAmbientMap_support X x)
      (2 * p) _ (cycleComponentSmoothClosedLiftAmbientMap_imageOpen X x))

/-- The section on the smooth closed lift maps to the normalized component section. -/
@[simp] theorem cycleComponentSmoothSectionEquiv_apply :
    letI := cycleComponentSmoothLocusOver_hom_smoothOfRelativeDimension X x hx
    cycleComponentSmoothSectionEquiv X x hx
      (smoothClosedSupportCoclassSection (cycleComponentSmoothLocusAmbientOpenOver X x)
        (cycleComponentSmoothLocusOver X x) (cycleComponentSmoothLocusClosedLiftOver X x)
        (dim X.left - p) (dim X.left)) =
      cycleComponentSmoothSupportCoclassSection X x hx := rfl

/-- The degree-`2p` cohomology with support in the closure of a codimension-`p`
point is additively isomorphic to the rational numbers. -/
def cycleComponentSupportedClassEquiv :
    ℚ ≃+ CycleComponentSupportedCohomology X x p :=
  letI := cycleComponentSmoothLocusOver_hom_smoothOfRelativeDimension X x hx
  letI := cycleComponentSmoothLocusOver_connectedSpace X x
  let z := Classical.arbitrary (ComplexPoint (cycleComponentSmoothLocusOver X x))
  (smoothClosedSupportSectionEquiv (cycleComponentSmoothLocusAmbientOpenOver X x)
    (cycleComponentSmoothLocusOver X x) (cycleComponentSmoothLocusClosedLiftOver X x)
    (dim X.left - p) (dim X.left) z).trans
      ((cycleComponentSmoothSectionEquiv X x hx).trans
        (cycleComponentSupportedClassNormalizationIso X x hx).symm)

set_option maxRecDepth 4096 in
/-- The equivalence sends one to the supported fundamental class of the component. -/
@[simp] theorem cycleComponentSupportedClassEquiv_one :
    cycleComponentSupportedClassEquiv X x hx 1 = cycleComponentSupportedInjectiveClass X x hx := by
  let := cycleComponentSmoothLocusOver_hom_smoothOfRelativeDimension X x hx
  let := cycleComponentSmoothLocusOver_connectedSpace X x
  dsimp only [cycleComponentSupportedClassEquiv, AddEquiv.trans_apply]
  rw [smoothClosedSupportSectionEquiv_one]
  exact congrArg (cycleComponentSupportedClassNormalizationIso X x hx).symm
    (cycleComponentSmoothSectionEquiv_apply X x hx)

set_option maxRecDepth 4096 in
/-- The fundamental class is nonzero before forgetting support. -/
theorem cycleComponentSupportedInjectiveClass_ne_zero :
    cycleComponentSupportedInjectiveClass X x hx ≠ 0 := by
  rw [← cycleComponentSupportedClassEquiv_one]
  let e := cycleComponentSupportedClassEquiv X x hx
  exact fun h => one_ne_zero ((map_eq_zero_iff e e.injective).mp h)

end AlgebraicGeometry.ComplexPoint
