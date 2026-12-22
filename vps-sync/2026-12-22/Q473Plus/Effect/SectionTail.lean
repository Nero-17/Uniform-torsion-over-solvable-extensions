import Q473Plus.Effect.MarkedTail
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query Q473Plus.Effect.Payload MvPolynomial Module
variable {Ω : Type} [Field Ω] {r t : ℕ}

theorem section_rank_formula (I : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    {W : Type} [AddCommGroup W] [Module Ω W]
    (res : ↥(homogeneousSubmodule (Fin 1 × Fin r) Ω t) →ₗ[Ω] W)
    (onto : Function.Surjective res) (ker : ∀ f, res f = 0 ↔ f.val ∈ I) :
    pieceDimension I t + finrank Ω W = chartCount r t := by
  obtain ⟨L,_⟩ := chart_standard_basis (Ω := Ω) (fun _ : ℕ => (1:Ω)) 0 rfl r t
  let F := res.comp L.toLinearMap
  have surj : Function.Surjective F := onto.comp L.surjective
  have hker : LinearMap.ker F = degreeRelations L I := by
    ext x
    exact ker (L x)
  have e := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,hker,degreeRelations_finrank,
      finrank_pi,Fintype.card_fin] at e
  exact (Nat.add_comm _ _).trans e

def sectionRank (I : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) (t a : ℕ) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module Ω W)
    (res : ↥(homogeneousSubmodule (Fin 1 × Fin r) Ω t) →ₗ[Ω] W),
    Function.Surjective res ∧ (∀ f, res f = 0 ↔ f.val ∈ I) ∧ finrank Ω W = a

theorem sectionRank.dimension {I : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)} {a : ℕ}
    (h : sectionRank I t a) : pieceDimension I t + a = chartCount r t := by
  obtain ⟨W,add,modu,res,onto,ker,rfl⟩ := h
  exact section_rank_formula I res onto ker
end Q473Plus.Effect.RankTables.StandardChart
open CategoryTheory AlgebraicGeometry Q473.DepthBridge.GeometricDescent
open Q473Plus.Effect.Atlas UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformPoints.PointBounds
open scoped TensorProduct
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge
namespace Q473Plus.Effect.RankTables
open MvPolynomial
open Q473.Polar Module Q473Plus.Effect.Coleman Q473.Variety Matrix
open scoped Matrix.Norms.Frobenius
variable {E R V : Type} [Ring E] [StarRing E] [Ring R]
    [Algebra ℚ R] [StarRing R]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V]
open StandardChart
open Q473Plus.Effect.Payload Q473Plus.Effect.Atlas.Query
set_option maxHeartbeats 3000000 in
def section_tail_chart_betti [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] {d : ℕ}
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (hm : 0 < A.dim)
    (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety)
    (analytic : GeometricUniformisation) (factor : MilneGeometricFactor P.variety)
    (identify : E ≃+* ↥(geometricEndRing P.variety))
    {D₀ : Type} [AddCommGroup D₀] (μ : P.variety.Points →+ D₀) (injμ : Function.Injective μ)
    (dual : ↥(geometricEndRing P.variety) → D₀ →+ D₀)
    (adjμ : ∀ f x, dual (identify f) (μ x) = μ ((identify (star f)).val x))
    (F : WeilFamily P.variety identify)
    (count : Count) (decideSentence : Query ℕ Empty → Bool)
    (correct : ∀ (Ω : Type) [Field Ω] [Algebra (AlgebraicClosure ℚ) Ω] [IsAlgClosed Ω],
      ∀ q, decideSentence q = true ↔ Query.holds (levelCoefficient A.dim) q (Empty.elim : Empty → Ω))
    (heField : Module.finrank ℚ K ≤ d)
    (ref : HilbertReference (AlgebraicClosure K))
    (S : StandardChart A.dim) (ι₀ : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    (x : Fin (S.matrix.p + (4*A.dim+4*A.dim+1) * embeddingRank A.dim) → AlgebraicClosure K)
    (T : ℕ)
    (seq :
      let c := ι₀ ∘ levelCoefficient A.dim
      let idx : Fin S.matrix.p ⊕ (Fin (4*A.dim+4*A.dim+1) × Fin (embeddingRank A.dim)) ≃
          Fin (S.matrix.p + (4*A.dim+4*A.dim+1) * embeddingRank A.dim) :=
        (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
      let j := idx ∘ Sum.inl
      ∀ t ≥ T, ∃ a g : ℕ,
        sectionRank (coneIdeal c S.matrix.data.eqX (x ∘ j)) t a ∧
        sectionRank (coneIdeal c S.matrix.data.graph (x ∘ j)) t g ∧
        (a : ℤ)^2 = (2*(level A.dim : ℤ)*t)^(2*(4*A.dim)) ∧
        (g : ℤ)^2 = (graphPolarMatrix (2*level A.dim*t)).det^(2*(4*A.dim))) :=
  marked_tail_chart_betti (R := R) (V := V) A hm B P analytic factor identify μ injμ dual adjμ F
    count decideSentence correct heField ref S ι₀ x T (by
      intro c idx j t ht
      obtain ⟨a,g,ha,hg,eqA,eqG⟩ := seq t ht
      exact ⟨a,g,ha.dimension,hg.dimension,eqA,eqG⟩)
end Q473Plus.Effect.RankTables
