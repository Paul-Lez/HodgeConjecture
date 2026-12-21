/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.SmoothPair.CoclassSection
public import Other.AlgebraicTopology.Support.NormalStalk

/-!
# Stalks of the relative cohomology sheaf for a smooth closed immersion

On the image the germ of the glued section generates the stalk in degree twice the
complex codimension. The stalks vanish off the image and in all other degrees.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace AlgebraicTopology.Singular

namespace AlgebraicGeometry.ComplexPoint

variable (X Y : Over (Spec ↧ℂ)) (i : Y ⟶ X) (m d : ℕ)
  [SmoothOfRelativeDimension m Y.hom] [SmoothOfRelativeDimension d X.hom]
  [IsClosedImmersion i.left] (z : ComplexPoint Y)

/-- The stalk in degree twice the complex codimension, at a point of the image. -/
def smoothClosedSupportStalkEquiv :
    ℚ ≃+ (smoothClosedSupportCoclassSheaf X Y i m d).presheaf.stalk (Point.map i z) :=
  normalStalkEquiv (X := TopCat.of (ComplexPoint X))
    (closedImmersionHolomorphicFlatteningChart X Y i m d z) (Set.range (Point.map i))
    (closedImmersionHolomorphicFlatteningChart_mem_range_iff X Y i m d z)
    (Point.map i z) (closedImmersionHolomorphicFlatteningChart_mem_source X Y i m d z)
    (congrArg Prod.snd (closedImmersionHolomorphicFlatteningChart_center X Y i m d z))

/-- The image of one is the germ of the glued section. -/
@[simp] theorem smoothClosedSupportStalkEquiv_one :
    smoothClosedSupportStalkEquiv X Y i m d z 1 =
      (smoothClosedSupportCoclassSheaf X Y i m d).presheaf.Γgerm (Point.map i z)
        (smoothClosedSupportCoclassSection X Y i m d) := by
  rw [smoothClosedSupportCoclassSection_germ,
    smoothClosedSupportCoclassStalk_eq_chartGerm X Y i m d z _
      (mem_smoothClosedSupportChartOpen X Y i m d z)]
  exact normalStalkEquiv_one (X := TopCat.of (ComplexPoint X))
    (closedImmersionHolomorphicFlatteningChart X Y i m d z) (Set.range (Point.map i))
    (closedImmersionHolomorphicFlatteningChart_mem_range_iff X Y i m d z)
    (Point.map i z) (closedImmersionHolomorphicFlatteningChart_mem_source X Y i m d z)
    (congrArg Prod.snd (closedImmersionHolomorphicFlatteningChart_center X Y i m d z))

/-- At a point of the image the other relative cohomology stalks vanish. -/
theorem smoothClosedSupportStalk_subsingleton (n : ℕ) (hn : n ≠ 2 * (d - m)) :
    Subsingleton ((supportRelativeCohomologySheaf (TopCat.of (ComplexPoint X))
      (Set.range (Point.map i)) n).presheaf.stalk (Point.map i z)) :=
  normalStalk_subsingleton (X := TopCat.of (ComplexPoint X))
    (closedImmersionHolomorphicFlatteningChart X Y i m d z) (Set.range (Point.map i))
    (closedImmersionHolomorphicFlatteningChart_mem_range_iff X Y i m d z)
    (Point.map i z) (closedImmersionHolomorphicFlatteningChart_mem_source X Y i m d z)
    (congrArg Prod.snd (closedImmersionHolomorphicFlatteningChart_center X Y i m d z)) n hn

/-- The relative stalk is nonzero exactly on the closed image and in
twice the complex codimension. -/
theorem smoothClosedSupportStalk_nontrivial_iff (x : ComplexPoint X) (n : ℕ) :
    Nontrivial ((supportRelativeCohomologySheaf (TopCat.of (ComplexPoint X))
      (Set.range (Point.map i)) n).presheaf.stalk x) ↔
      x ∈ Set.range (Point.map i) ∧ n = 2 * (d - m) := by
  constructor
  · intro h
    have hx : x ∈ Set.range (Point.map i) := by
      by_contra hout
      exact (not_subsingleton_iff_nontrivial.mpr h) (supportStalk_subsingleton_of_notMem
        (X := TopCat.of (ComplexPoint X))
        (Set.range (Point.map i)) x (isClosed_range_map_of_closedImmersion i) hout n)
    refine ⟨hx, ?_⟩
    obtain ⟨y, rfl⟩ := hx
    by_contra hn
    exact (not_subsingleton_iff_nontrivial.mpr h)
      (smoothClosedSupportStalk_subsingleton X Y i m d y n hn)
  · rintro ⟨⟨y, rfl⟩, rfl⟩
    exact (smoothClosedSupportStalkEquiv X Y i m d y).injective.nontrivial

/-- The glued section detects every point of the closed image. -/
theorem smoothClosedSupportCoclassSection_germ_ne_zero_iff (x : ComplexPoint X) :
    (smoothClosedSupportCoclassSheaf X Y i m d).presheaf.Γgerm x
      (smoothClosedSupportCoclassSection X Y i m d) ≠ 0 ↔ x ∈ Set.range (Point.map i) := by
  constructor
  · intro h
    by_contra hout
    exact h ((smoothClosedSupportCoclassSection_germ X Y i m d x).trans
      (smoothClosedSupportCoclassStalk_eq_zero X Y i m d x hout))
  · rintro ⟨y, rfl⟩
    rw [← smoothClosedSupportStalkEquiv_one]
    exact fun h => one_ne_zero ((smoothClosedSupportStalkEquiv X Y i m d y).injective
      (h.trans (map_zero _).symm))

end AlgebraicGeometry.ComplexPoint
