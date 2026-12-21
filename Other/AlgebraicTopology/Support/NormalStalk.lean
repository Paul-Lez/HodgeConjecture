/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.NormalProjectionCoclass
public import HodgeConjecture.Lemmas.AlgebraicTopology.Support.RelativeCohomologySheaf

/-!
# Relative cohomology stalks in a normal chart

In complex codimension `c`, the normal projection coclass generates the stalk in
degree `2 * c`. The other stalks vanish.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf

namespace AlgebraicTopology.Singular

section Chart

variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : ℕ} (e : OpenPartialHomeomorph X (E × (Fin c → ℂ)))
  (S : Set X) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
  (x : X) (hx : x ∈ e.source) (h0 : (e x).2 = 0)

include h0 in
/-- On a normal ball, every relative class is a unique multiple of the
normal projection coclass. Evaluation on the normal class gives the coefficient. -/
private theorem normalBall_bijective :
    Function.Bijective (LinearMap.toSpanSingleton ℚ _
      (chartNormalProjectionCoclass E c e S hS (flattenedSupportNeighborhood E c e x hx)
        (flattenedSupportNeighborhood_subset_source E c e x hx))) := by
  let W := flattenedSupportNeighborhood E c e x hx
  let P := neighborhoodSupportComplementPair (W : Set X) S
  let γ := chartNormalProjectionCoclass E c e S hS W
    (flattenedSupportNeighborhood_subset_source E c e x hx)
  let z := flattenedSupportNormalClass E c e x hx S hS h0
  let D := relativeCohomologyEquivDualHomology ℚ P (2 * c)
  have hγ : D γ z = 1 := chartNormalProjectionCoclass_apply_normalClass E c e S hS x hx h0
  have heval (r : ℚ) : D (r • γ) z = r := by
    rw [map_smul, LinearMap.smul_apply, hγ, smul_eq_mul, mul_one]
  constructor
  · intro a b hab
    exact (heval a).symm.trans ((congrArg (fun α => D α z) hab).trans (heval b))
  · intro α
    refine ⟨D α z, ?_⟩
    change D α z • γ = α
    apply D.injective
    apply LinearMap.ext
    intro w
    obtain ⟨r, rfl⟩ := (Submodule.span_singleton_eq_top_iff ℚ z).mp
      (span_flattenedSupportNormalClass_eq_top E c e S hS x hx h0) w
    rw [map_smul, heval, map_smul]

include hx h0 in
/-- These normal balls form a cofinal family of neighborhoods at the point. -/
theorem exists_bijective_normalBall (V : Opens X) (hxV : x ∈ V) :
    ∃ (W : Opens X) (_ : W ≤ V) (hW : (W : Set X) ⊆ e.source), x ∈ W ∧
      Function.Bijective (LinearMap.toSpanSingleton ℚ _
        (chartNormalProjectionCoclass E c e S hS W hW)) ∧
      ∀ n : ℕ, n ≠ 2 * c →
        Subsingleton (RelativeCohomology ℚ (neighborhoodSupportComplementPair W S) n) := by
  let er := e.restrOpen V V.isOpen
  have hxr : x ∈ er.source := ⟨hx, hxV⟩
  have hSr : ∀ y ∈ er.source, y ∈ S ↔ (er y).2 = 0 := fun y hy => hS y hy.1
  have hr := flattenedSupportNeighborhood_subset_source E c er x hxr
  refine ⟨flattenedSupportNeighborhood E c er x hxr, fun _ hy => (hr hy).2,
    fun _ hy => (hr hy).1, mem_flattenedSupportNeighborhood E c er x hxr,
    normalBall_bijective er S hSr x hxr h0, ?_⟩
  intro n hn
  exact relativeCohomology_subsingleton ℚ _ n (ModuleCat.subsingleton_of_isZero
    ((standardComplexLocalHomology_isZero_of_ne c n hn).of_iso
      (flattenedSupportRelativeHomologyIso E c er x hxr S hSr h0 n)))

end Chart

end AlgebraicTopology.Singular

namespace TopCat.Presheaf

variable {X : TopCat.{0}} (P : TopCat.Presheaf AddCommGrpCat X)
  (x : X) (U : Opens X) (hx : x ∈ U)

/-- A family of classes parametrizes the stalk if its restrictions parametrize the
sections over a cofinal family of neighborhoods. -/
theorem germ_bijective_of_cofinal {A : Type} (v : A → P.obj (op U))
    (hv : ∀ V : Opens X, V ≤ U → x ∈ V → ∃ W : Opens X, W ≤ V ∧ x ∈ W ∧
      ∀ i : W ⟶ U, Function.Bijective (fun a => P.map i.op (v a))) :
    Function.Bijective (fun a => P.germ U x hx (v a)) := by
  constructor
  · intro a b hab
    obtain ⟨V, hxV, i, j, h⟩ := P.germ_eq x hx hx (v a) (v b) hab
    obtain ⟨W, hWV, _, hW⟩ := hv V i.le hxV
    rw [Subsingleton.elim j i] at h
    let k := homOfLE hWV
    apply (hW (k ≫ i)).injective
    simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using
      congrArg (P.map k.op) h
  · intro g
    obtain ⟨V, hVU, hxV, s, hs⟩ := P.exists_le_germ_eq g hx
    obtain ⟨W, hWV, hxW, hW⟩ := hv V hVU hxV
    obtain ⟨a, ha⟩ := (hW (homOfLE (hWV.trans hVU))).surjective (P.map (homOfLE hWV).op s)
    refine ⟨a, ?_⟩
    exact (P.germ_res_apply _ x hxW (v a)).symm.trans
      ((congrArg (P.germ W x hxW) ha).trans ((P.germ_res_apply _ x hxW s).trans hs))

/-- Sheafification does not change the stalk. -/
def stalkSheafifyEquiv : P.stalk x ≃+
    TopCat.Presheaf.stalk (X := X) (C := AddCommGrpCat)
      ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).obj P).obj x :=
  let f := (stalkFunctor AddCommGrpCat x).map
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P)
  have : IsIso f := stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat P
  AddEquiv.ofBijective f.hom (ConcreteCategory.bijective_of_isIso f)

end TopCat.Presheaf

namespace AlgebraicTopology.Singular

section Germ

variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : ℕ} (e : OpenPartialHomeomorph X (E × (Fin c → ℂ)))
  (S : Set X) (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
  (x : X) (hx : x ∈ e.source) (h0 : (e x).2 = 0)

/-- The complex orientation identifies the top normal stalk with the additive
group of rational numbers. A rational number acts on the chart class before
taking its germ. -/
def normalStalkEquiv (h0 : (e x).2 = 0) :
    ℚ ≃+ (supportRelativeCohomologySheaf X S (2 * c)).presheaf.stalk x := by
  let U : Opens X := ⟨e.source, e.open_source⟩
  let P := supportRelativeCohomologyPresheaf X S (2 * c)
  let γ := chartNormalProjectionCoclass E c e S hS U (le_refl _)
  let v : ℚ →+ P.obj (op U) := (LinearMap.toSpanSingleton ℚ _ γ).toAddMonoidHom
  refine (AddEquiv.ofBijective ((P.germ U x hx).hom.comp v) ?_).trans (stalkSheafifyEquiv P x)
  apply germ_bijective_of_cofinal P x U hx v
  intro V _ hxV
  obtain ⟨W, hWV, hW, hxW, hbij, _⟩ := exists_bijective_normalBall e S hS x hx h0 V hxV
  refine ⟨W, hWV, hxW, fun i => ?_⟩
  change Function.Bijective (fun a : ℚ => relativeCohomologyMap ℚ (2 * c)
    (neighborhoodSupportInclusionPairMap hW S) (a • γ))
  have heq : relativeCohomologyMap ℚ (2 * c)
      (neighborhoodSupportInclusionPairMap hW S) γ =
        chartNormalProjectionCoclass E c e S hS W hW :=
    chartNormalProjectionCoclass_restrict E c e S hS hW (le_refl _)
  simp only [map_smul, heq]
  exact hbij

@[simp] theorem normalStalkEquiv_one :
    normalStalkEquiv e S hS x hx h0 1 =
      supportRelativeCohomologyGerm X S (2 * c) ⟨e.source, e.open_source⟩ x hx
        (chartNormalProjectionCoclass E c e S hS e.source (le_refl _)) := by
  let U : Opens X := ⟨e.source, e.open_source⟩
  let P := supportRelativeCohomologyPresheaf X S (2 * c)
  let γ := chartNormalProjectionCoclass E c e S hS U (le_refl _)
  change (stalkFunctor AddCommGrpCat x).map (supportRelativeCohomologyToSheaf X S (2 * c))
    (P.germ U x hx ((1 : ℚ) • γ)) = _
  rw [one_smul]
  exact stalkFunctor_map_germ_apply U x hx (supportRelativeCohomologyToSheaf X S (2 * c)) γ

include hx h0 hS in
/-- All other degrees vanish at points of this smooth support. -/
theorem normalStalk_subsingleton (n : ℕ) (hn : n ≠ 2 * c) :
    Subsingleton ((supportRelativeCohomologySheaf X S n).presheaf.stalk x) := by
  let P := supportRelativeCohomologyPresheaf X S n
  suffices Subsingleton (P.stalk x) from (stalkSheafifyEquiv P x).symm.injective.subsingleton
  suffices ∀ t : P.stalk x, t = 0 from ⟨fun a b => (this a).trans (this b).symm⟩
  intro t
  obtain ⟨V, hxV, a, rfl⟩ := P.exists_germ_eq t
  obtain ⟨W, hWV, _, hxW, _, hzero⟩ := exists_bijective_normalBall e S hS x hx h0 V hxV
  have : Subsingleton (P.obj (op W)) := hzero n hn
  rw [← P.germ_res_apply (homOfLE hWV) x hxW a,
    Subsingleton.elim (P.map (homOfLE hWV).op a) 0, map_zero]

/-- All relative stalks vanish outside a closed support. -/
theorem supportStalk_subsingleton_of_notMem (hclosed : IsClosed S) (hout : x ∉ S) (n : ℕ) :
    Subsingleton ((supportRelativeCohomologySheaf X S n).presheaf.stalk x) := by
  let P := supportRelativeCohomologyPresheaf X S n
  suffices Subsingleton (P.stalk x) from (stalkSheafifyEquiv P x).symm.injective.subsingleton
  suffices ∀ t : P.stalk x, t = 0 from ⟨fun a b => (this a).trans (this b).symm⟩
  intro t
  let U : Opens X := ⟨Sᶜ, hclosed.isOpen_compl⟩
  obtain ⟨V, hVU, hxV, a, rfl⟩ := P.exists_le_germ_eq t (V := U) hout
  have : Subsingleton (P.obj (op V)) :=
    neighborhoodSupportRelativeCohomology_subsingleton X S n V (fun _ hy => hVU hy)
  rw [Subsingleton.elim a 0, map_zero]

end Germ

end AlgebraicTopology.Singular
