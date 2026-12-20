import CommonSourceIso
import HilbertChartSpec
import HilbertFormulaPresentation

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas GeometricFamily.Ranked.ChildTags

set_option maxHeartbeats 2500000

theorem hilbert_affine_presentation {K : Type} [Field K] {T : Scheme.{0}}
    (t : T ⟶ Spec (.of K)) [IsAffine T] [LocallyOfFiniteType t] :
    ∃ n : ℕ, ∃ E : List (Formula K (Fin n)), ∃ g : T ≅ Spec (.of (affineEquations E)),
      g.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K (affineEquations E))) = t := by
  obtain ⟨A,a,ft,j,hj⟩ := hilbert_chart_spec t
  letI := a
  letI := ft
  obtain ⟨n,x,E,full,rel⟩ := hilbert_formula_presentation K A
  obtain ⟨e⟩ := sourceEquationIso E x full rel
  let i : CommRingCat.of (affineEquations E) ≅ A :=
    { hom := CommRingCat.ofHom e.toRingHom
      inv := CommRingCat.ofHom e.symm.toRingHom
      hom_inv_id := by apply ConcreteCategory.hom_ext; intro z; exact e.symm_apply_apply z
      inv_hom_id := by apply ConcreteCategory.hom_ext; intro z; exact e.apply_symm_apply z }
  let s : Spec A ≅ Spec (.of (affineEquations E)) :=
    { hom := Spec.map i.hom
      inv := Spec.map i.inv
      hom_inv_id := by rw [← Spec.map_comp, i.inv_hom_id, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, i.hom_inv_id, Spec.map_id] }
  refine ⟨n,E,j ≪≫ s,?_⟩
  change (j.hom ≫ Spec.map i.hom) ≫ _ = t
  have comm : CommRingCat.ofHom (algebraMap K (affineEquations E)) ≫ i.hom =
      CommRingCat.ofHom (algebraMap K A) := by
    ext z
    exact e.commutes z
  rw [Category.assoc, ← Spec.map_comp, comm]
  exact hj

theorem hilbert_cover_presentation {K : Type} [Field K] {X : Scheme.{0}}
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    [∀ i, IsAffine (U.X i)] :
    ∃ r : U.I₀ → ℕ, ∃ E : ∀ i, List (Formula K (Fin (r i))),
      ∃ charts : ∀ i, U.X i ≅ Spec (.of (affineEquations (E i))),
      ∀ i, (charts i).hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap K (affineEquations (E i)))) = U.f i ≫ p := by
  choose r E charts base using fun i => hilbert_affine_presentation (U.f i ≫ p)
  exact ⟨r,E,charts,base⟩

end Q473Plus.Effect.Payload
