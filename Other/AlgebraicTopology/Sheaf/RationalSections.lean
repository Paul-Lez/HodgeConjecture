/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Field.Rat

/-!
# Global sections with a normalized generator on a connected support

The coefficient of any section is locally constant. Clearing denominators expresses
equality to a given rational coefficient as equality of germs of two sections.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf

namespace TopCat.Sheaf

universe u

variable {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)

section

variable (s t : F.presheaf.obj (op ⊤))

/-- The locus where two global sections have equal germs is open. -/
theorem isOpen_Γgerm_eq :
    IsOpen {x : X | F.presheaf.Γgerm x s = F.presheaf.Γgerm x t} := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro x hx
  obtain ⟨V, hxV, i, j, h⟩ :=
    F.presheaf.germ_eq (U := ⊤) (V := ⊤) x True.intro True.intro s t hx
  refine ⟨V, ?_, V.isOpen, hxV⟩
  intro y hy
  exact (F.presheaf.Γgerm_res_apply (i := i) y hy s).symm.trans
    ((congrArg (F.presheaf.germ V y hy) h).trans (F.presheaf.Γgerm_res_apply (i := j) y hy t))

end

/-- Multiplication by a natural number is bijective on global sections if it is
bijective on all stalks. -/
private theorem nsmul_bijective_of_stalk (n : ℕ)
    (h : ∀ x : X, Function.Bijective (fun t : F.presheaf.stalk x => n • t)) :
    Function.Bijective (fun s : F.presheaf.obj (op ⊤) => n • s) := by
  let f : F ⟶ F := ⟨n • 𝟙 F.obj⟩
  apply app_bijective_of_stalkFunctor_map_bijective f ⊤
  intro x _
  dsimp only [f]
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  exact h x

private theorem nsmul_bijective_of_rat {A : Type u} [AddCommGroup A]
    (e : ℚ ≃+ A) (n : ℕ) (hn : n ≠ 0) :
    Function.Bijective (fun a : A => n • a) := by
  have h : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  constructor
  · intro a b hab
    apply e.symm.injective
    apply mul_left_cancel₀ h
    simpa only [map_nsmul, nsmul_eq_mul] using congrArg e.symm hab
  · intro a
    refine ⟨e (e.symm a / n), ?_⟩
    change n • e _ = a
    rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ h, AddEquiv.apply_symm_apply]

variable {Y : Type*} [TopologicalSpace Y] (f : Y → X)
  (e : ∀ y, ℚ ≃+ F.presheaf.stalk (f y)) (u : F.presheaf.obj (op ⊤))
  (hu : ∀ y, e y 1 = F.presheaf.Γgerm (f y) u)

omit [TopologicalSpace Y] in
include hu in
private theorem germ_coeff_eq_iff (s : F.presheaf.obj (op ⊤)) (y : Y) (q : ℚ) :
    (e y).symm (F.presheaf.Γgerm (f y) s) = q ↔
      F.presheaf.Γgerm (f y) (q.den • s) = F.presheaf.Γgerm (f y) (q.num • u) := by
  rw [map_nsmul, map_zsmul, ← hu y, ← (e y).symm.injective.eq_iff,
    map_nsmul, map_zsmul, AddEquiv.symm_apply_apply, nsmul_eq_mul, zsmul_eq_mul,
    mul_one, ← Rat.den_mul_eq_num]
  exact (mul_right_inj' (Nat.cast_ne_zero.mpr q.den_ne_zero)).symm

include hu in
/-- A section giving the normalized rational generator on a connected support
identifies global sections with any stalk on the support. -/
theorem Γgerm_bijective_of_rat [PreconnectedSpace Y] (hf : Continuous f)
    (hout : ∀ x, x ∉ Set.range f → Subsingleton (F.presheaf.stalk x)) (z : Y) :
    Function.Bijective (F.presheaf.Γgerm (f z)) := by
  constructor
  · have hloc (s : F.presheaf.obj (op ⊤)) :
        IsLocallyConstant (fun y => (e y).symm (F.presheaf.Γgerm (f y) s)) := by
      apply IsLocallyConstant.iff_isOpen_fiber.mpr
      intro q
      convert (F.isOpen_Γgerm_eq (q.den • s) (q.num • u)).preimage hf using 1
      ext y
      exact germ_coeff_eq_iff F f e u hu s y q
    intro s t h
    apply TopCat.Presheaf.section_ext F ⊤ s t
    intro x _
    by_cases hx : x ∈ Set.range f
    · obtain ⟨y, rfl⟩ := hx
      apply (e y).symm.injective
      exact ((hloc s).apply_eq_of_preconnectedSpace y z).trans
        ((congrArg (e z).symm h).trans ((hloc t).apply_eq_of_preconnectedSpace z y))
    · exact (hout x hx).elim _ _
  · intro a
    let q := (e z).symm a
    have hbij : ∀ x : X, Function.Bijective (fun t : F.presheaf.stalk x => q.den • t) := by
      intro x
      by_cases hx : x ∈ Set.range f
      · obtain ⟨y, rfl⟩ := hx
        exact nsmul_bijective_of_rat (e y) _ q.den_ne_zero
      · have := hout x hx
        exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨b, Subsingleton.elim _ _⟩⟩
    obtain ⟨s, hs⟩ := (nsmul_bijective_of_stalk F _ hbij).surjective (q.num • u)
    refine ⟨s, (e z).symm.injective ?_⟩
    exact (germ_coeff_eq_iff F f e u hu s z q).mpr (congrArg (F.presheaf.Γgerm (f z)) hs)

end TopCat.Sheaf
