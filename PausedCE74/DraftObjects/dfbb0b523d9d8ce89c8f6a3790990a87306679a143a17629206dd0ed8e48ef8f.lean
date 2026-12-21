import Legendre473InfinityOrigin

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473.Legendre473

variable (plus : Over.mk legendreToBase ⨯ Over.mk legendreToBase ⟶ Over.mk legendreToBase)
  (inv : Over.mk legendreToBase ⟶ Over.mk legendreToBase)

theorem pair_zero_field_infinity (L : Type) [Field L] [Algebra ℚ L] :
    ((pairOperations plus inv infinityOrigin).zero
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ L))))).left =
        Spec.map (CommRingCat.ofHom (infinityEval L).toRingHom) ≫ legendreInr := by
  rw [pair_zero_at_infinity]
  change Spec.map (CommRingCat.ofHom (algebraMap ℚ L)) ≫ rationalInfinity = _
  let f : Chart true →ₐ[ℚ] L := (Algebra.ofId ℚ L).comp (infinityEval ℚ)
  have hf : f = infinityEval L := by
    apply infinityEval_unique
    simp [f, infinityEval, chartEval_x]
  rw [rationalInfinity, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom f.toRingHom) ≫ legendreInr = _
  rw [hf]

theorem fieldCheck_of_infinity_chart
    (h : ∀ (L : Type) [Field L] [Algebra ℚ L],
      ∃ (G : Type) (inst : AddCommGroup G)
        (f : (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ L))) ⟶
          Over.mk legendreToBase) → G),
        letI := inst
        Function.Injective f ∧
        (∀ p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ L))) ⟶
          Over.mk legendreToBase, p.left = Spec.map (CommRingCat.ofHom (infinityEval L).toRingHom) ≫
          legendreInr → f p = 0) ∧
        (∀ p, f (p ≫ inv) = -f p) ∧
        ∀ p q, f (prod.lift p q ≫ plus) = f p + f q) :
    Q473.Variety.Law.FieldCheck (pairOperations plus inv infinityOrigin) := by
  intro L i s
  obtain ⟨φ, rfl⟩ := Spec.map_surjective s
  letI : Algebra ℚ L := φ.hom.toAlgebra
  obtain ⟨G, inst, f, hi, hz, hn, ha⟩ := h L
  exact ⟨G, inst, f, hi, hz _ (pair_zero_field_infinity plus inv L), hn, ha⟩

end Q473.Legendre473
