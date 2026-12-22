import Q473Plus.Effect.AffineSectionPoint
import Q473Plus.Effect.AllChartGenerates
import Q473Plus.Effect.LiveIndices
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
variable {X : Scheme.{0}} {K I Ω : Type} [Field K] [Fintype I] [Field Ω] [Algebra K Ω]
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsClosedImmersion (prod.lift π g)] {n : ℕ} (e : Fin n ≃ I)
    (E : Fin n → List (Formula K (Fin n)))

theorem all_patch_point (rel : allPatchRelations π g e E) (i : Fin n) (x : Fin n → Ω)
    (hx : ∀ p ∈ E i, chartExpression x p = 0) :
    ∃ y : Spec (CommRingCat.of Ω) ⟶ X,
      y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ∧
      ∃ hv : ⊤ ≤ y ⁻¹ᵁ (g ⁻¹ᵁ coordOpen (e i)), ∀ k,
        chartScalar y hv (g.app _ (coordRatio (e k) (e i))) = x k := by
  let V := g ⁻¹ᵁ coordOpen (e i)
  let _ := (baseRing π V).toAlgebra
  obtain ⟨f,hf⟩ := (patch_points _ (all_chart_generates π g e i) (E i) (rel i) x).mp hx
  let k : live g := ⟨e i,(section_nonempty V).mp f.toRingHom.domain_nontrivial⟩
  have av : IsAffineOpen V := projective_affine g π k
  obtain ⟨y,hy,hv,val⟩ := affine_section_point π av f
  exact ⟨y,hy,hv,fun j => (val _).trans (hf j)⟩

theorem all_patch_point_eval (rel : allPatchRelations π g e E) (i : Fin n) (x : Fin n → Ω)
    (hx : ∀ p ∈ E i, MvPolynomial.eval x (p.poly (algebraMap K Ω)) = 0) :
    ∃ y : Spec (CommRingCat.of Ω) ⟶ X,
      y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ∧
      ∃ hv : ⊤ ≤ y ⁻¹ᵁ (g ⁻¹ᵁ coordOpen (e i)), ∀ k,
        chartScalar y hv (g.app _ (coordRatio (e k) (e i))) = x k := by
  apply all_patch_point π g e E rel i x
  intro p hp
  have eq : chartExpression x p = MvPolynomial.eval x (p.poly (algebraMap K Ω)) := by
    clear hp
    induction p <;> simp_all [chartExpression,Formula.poly]
  exact eq.trans (hx p hp)
end Q473Plus.Effect.Payload
