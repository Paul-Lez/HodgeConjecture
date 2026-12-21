/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Other.AlgebraicGeometry.Cycle.SmoothPair.StalkPurity
public import Other.AlgebraicTopology.Sheaf.RationalSections

/-! # Global sections on a connected smooth closed support -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicTopology.Singular

namespace AlgebraicGeometry.ComplexPoint

variable (X Y : Over (Spec ↧ℂ)) (i : Y ⟶ X) (m d : ℕ)
  [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
  [IsClosedImmersion i.left] [PreconnectedSpace (ComplexPoint Y)] (z : ComplexPoint Y)

/-- Evaluation at a point on a connected smooth support determines a unique section. -/
theorem smoothClosedSupport_germ_bijective :
    Function.Bijective
      ((smoothClosedSupportCoclassSheaf X Y i m d).presheaf.Γgerm (Point.map i z)) := by
  apply TopCat.Sheaf.Γgerm_bijective_of_rat
    (smoothClosedSupportCoclassSheaf X Y i m d) (Point.map i)
    (smoothClosedSupportStalkEquiv X Y i m d) (smoothClosedSupportCoclassSection X Y i m d)
    (smoothClosedSupportStalkEquiv_one X Y i m d) (Point.continuous_map i) _ z
  intro x hx
  exact supportStalk_subsingleton_of_notMem (X := TopCat.of (ComplexPoint X))
    (Set.range (Point.map i)) x (isClosed_range_map_of_closedImmersion i) hx _

/-- The global sections on a connected smooth closed support are parametrized by the
rational coefficient of the germ at any one point of the support. -/
def smoothClosedSupportSectionEquiv :
    ℚ ≃+ (smoothClosedSupportCoclassSheaf X Y i m d).presheaf.obj (op ⊤) :=
  (smoothClosedSupportStalkEquiv X Y i m d z).trans
    (AddEquiv.ofBijective
      ((smoothClosedSupportCoclassSheaf X Y i m d).presheaf.Γgerm (Point.map i z)).hom
      (smoothClosedSupport_germ_bijective X Y i m d z)).symm

/-- The glued normal coclass is the section with coefficient one. -/
@[simp] theorem smoothClosedSupportSectionEquiv_one :
    smoothClosedSupportSectionEquiv X Y i m d z 1 =
      smoothClosedSupportCoclassSection X Y i m d := by
  let e := AddEquiv.ofBijective
    ((smoothClosedSupportCoclassSheaf X Y i m d).presheaf.Γgerm (Point.map i z)).hom
    (smoothClosedSupport_germ_bijective X Y i m d z)
  change e.symm (smoothClosedSupportStalkEquiv X Y i m d z 1) = _
  rw [smoothClosedSupportStalkEquiv_one]
  exact e.symm_apply_apply _

end AlgebraicGeometry.ComplexPoint
