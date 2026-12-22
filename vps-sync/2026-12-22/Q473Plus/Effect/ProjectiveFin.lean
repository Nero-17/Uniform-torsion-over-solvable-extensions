import Mathlib
import Q473Plus.Effect.ProjectiveCoordinates
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousIdeal Graded
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {I J : Type}

def gradedRename (e : I ≃ J) : grading I →+*ᵍ grading J :=
  ⟨(MvPolynomial.rename e).toRingHom,fun {_ _} h =>
    MvPolynomial.IsHomogeneous.rename_isHomogeneous h⟩

lemma gradedRename_comp (e : I ≃ J) :
    (gradedRename e.symm).comp (gradedRename e) = GradedRingHom.id (grading I) := by
  ext x : 1
  change MvPolynomial.rename e.symm (MvPolynomial.rename e x) = x
  simp


lemma gradedRename_irrel (e : I ≃ J) :
    (grading J)₊ ≤ (grading I)₊.map (gradedRename e) := by
  refine toIdeal_le_toIdeal_iff.mp ((toIdeal_irrelevant_le _).mpr ?_)
  intro i hi x hx
  have hy : gradedRename e.symm x ∈ (grading I)₊.toIdeal :=
    (toIdeal_irrelevant_le _).mp le_rfl i hi ((gradedRename e.symm).map_mem hx)
  have h := Ideal.mem_map_of_mem (gradedRename e) hy
  change (gradedRename e).comp (gradedRename e.symm) x ∈ _ at h
  have eq : (gradedRename e).comp (gradedRename e.symm) = GradedRingHom.id (grading J) := gradedRename_comp e.symm
  rw [eq] at h
  exact h

lemma gradedRename_iso_id (e : I ≃ J) :
    Proj.map (gradedRename e.symm) (gradedRename_irrel _) ≫
    Proj.map (gradedRename e) (gradedRename_irrel _) = 𝟙 _ := by
  rw [← Proj.map_comp]
  convert Proj.map_id (𝒜 := grading I) using 2
  exact gradedRename_comp e

def projectiveReindex (e : I ≃ J) : projective I ≅ projective J where
  hom := Proj.map (gradedRename e.symm) (gradedRename_irrel _)
  inv := Proj.map (gradedRename e) (gradedRename_irrel _)
  hom_inv_id := gradedRename_iso_id e
  inv_hom_id := gradedRename_iso_id e.symm

theorem projective_fin {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (CommRingCat.of k)) [Fintype I] (g : X ⟶ projective I)
    [IsClosedImmersion (prod.lift t g)] :
    ∃ (r : ℕ) (f : X ⟶ projective (Fin (r+1))), IsClosedImmersion (prod.lift t f) := by
  have mem : g (genericPoint X) ∈ iSup (coordOpen (I := I)) := by rw [coord_cover]; trivial
  obtain ⟨i,_⟩ := TopologicalSpace.Opens.mem_iSup.mp mem
  have : Nonempty I := ⟨i⟩
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let e := projectiveReindex (Fintype.equivFinOfCardEq hr)
  refine ⟨r,g ≫ e.hom,?_⟩
  have he : prod.lift t (g ≫ e.hom) = prod.lift t g ≫ (prod.mapIso (Iso.refl _) e).hom := by
    ext <;> simp [prod.mapIso]
  rw [he]
  infer_instance
#print axioms projective_fin
end
end Q473Plus.Effect.Payload
