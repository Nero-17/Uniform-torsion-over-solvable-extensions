import MainChartAlgebra136
import MainSchemeBound132
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
theorem mainFiniteAtlas136 {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType π] [QuasiCompact π] :
    ∃ (I : Type) (_ : Finite I) (R : I → CommRingCat.{0})
      (u : ∀ i, Spec (R i) ⟶ X) (alg : ∀ i, Algebra K (R i))
      (n : I → ℕ) (E : ∀ i, List (MvPolynomial (Fin (n i)) K)),
      letI := alg;
      (∀ i, IsOpenImmersion (u i)) ∧ (∀ x : X, ∃ i, x ∈ Set.range (u i)) ∧
      (∀ i, u i ≫ π = Spec.algebraMap K (R i)) ∧
      (∀ i, Nonempty (R i ≃ₐ[K] (MvPolynomial (Fin (n i)) K ⧸ Ideal.span {q | q ∈ E i}))) ∧
      ∀ (L : Type) [Field L] [Algebra K L],
        ∃ chart : (Σ i, Degree.points {q | q ∈ E i} L) →
          {g : Spec (CommRingCat.of L) ⟶ X // g ≫ π = Spec.algebraMap K L},
          Function.Surjective chart := by
  classical
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  let U := X.affineOpenCover
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover
    (fun x : X => Set.range (U.f (U.idx x)))
    (fun x => (U.f (U.idx x)).isOpenEmbedding.isOpen_range.mem_nhds (U.covers x))
  let R := fun i : ↥s => U.X (U.idx i.val)
  let u : ∀ i : ↥s, Spec (R i) ⟶ X := fun i => U.f (U.idx i.val)
  letI : ∀ i : ↥s, IsOpenImmersion (u i) := fun i => by dsimp [u]; infer_instance
  have cover : ∀ x : X, ∃ i : ↥s, x ∈ Set.range (u i) := by
    intro x
    have hx : x ∈ (⊤ : Set X) := trivial
    rw [← hs, Set.mem_iUnion] at hx
    obtain ⟨w, hw⟩ := hx
    obtain ⟨hwt, hzw⟩ := Set.mem_iUnion.mp hw
    exact ⟨⟨w, hwt⟩, hzw⟩
  choose alg halg using fun i : ↥s => mainChartAlgebra136 (u i ≫ π)
  letI : ∀ i : ↥s, Algebra K (R i) := alg
  have base : ∀ i, u i ≫ π = Spec.algebraMap K (R i) := fun i => (halg i).1
  choose n E he using fun i : ↥s => (halg i).2
  refine ⟨↥s, inferInstance, R, u, alg, n, E, fun i => inferInstance, cover, base, he, ?_⟩
  intro L _ _
  choose param surj using fun i : ↥s => mainLocalPoints132 (L := L)
    {q | q ∈ E i} (R i) (Classical.choice (he i)) (u i ≫ π) (base i)
  exact mainAffineCover132 π u cover L (fun i => Degree.points {q | q ∈ E i} L) param surj
#print axioms mainFiniteAtlas136
end Q473Plus.Effect.FiniteProof
