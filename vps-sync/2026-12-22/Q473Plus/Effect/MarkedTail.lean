import Q473Plus.Effect.NoPure
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query Q473Plus.Effect.Payload MvPolynomial Module

theorem source_row_homogeneous {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {p r d : ℕ} (c : ℕ → k) (hc : c 0 = 1)
    (slot : Fin (chartCount r d) → Fin (chartCount r d) → Fin p)
    (x : Fin p → Ω) (i : Fin (chartCount r d)) :
    ∃ n, ((chartFormula 0 (chartStandard 0 r d) slot i).poly (familyCoeff c x)).IsHomogeneous n := by
  obtain ⟨L,basis⟩ := chart_standard_basis (Ω := Ω) c 0 hc r d
  refine ⟨d,?_⟩
  simp only [chartFormula_poly,basis]
  apply Submodule.sub_mem (homogeneousSubmodule (Fin 1 × Fin r) Ω d)
  · exact (L (Pi.single i 1)).property
  · apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (L (Pi.single j 1)).property

set_option maxHeartbeats 2400000 in
theorem marked_realization {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    {m p : ℕ} (S : StandardChart m) (c : ℕ → k) (hc : c 0 = 1)
    (j : Fin S.matrix.p → Fin p) (x : Fin p → Ω) (T : ℕ)
    (seq : ∀ t ≥ T, ∃ a g : ℕ,
      pieceDimension (coneIdeal c S.matrix.data.eqX (x ∘ j)) t + a = chartCount (embeddingRank m) t ∧
      pieceDimension (coneIdeal c S.matrix.data.graph (x ∘ j)) t + g = chartCount (graphWidth m) t ∧
      (a : ℤ)^2 = (2*(level m : ℤ)*t)^(2*(4*m)) ∧
      (g : ℤ)^2 = (graphPolarMatrix (2*level m*t)).det^(2*(4*m))) :
    RealizableHilbert Ω (embeddingRank m) (hilbertPolyX m) ∧
    RealizableHilbert Ω (graphWidth m) (hilbertPolyG m) := by
  have hl : 0 < level m := by have := level_large m; omega
  have pair (t : ℕ) (ht : T ≤ t) :
      pieceDimension (coneIdeal c S.matrix.data.eqX (x ∘ j)) t + hilbertX m t =
        chartCount (embeddingRank m) t ∧
      pieceDimension (coneIdeal c S.matrix.data.graph (x ∘ j)) t + hilbertG m t =
        chartCount (graphWidth m) t := by
    obtain ⟨a,g,ha,hg,aa,gg⟩ := seq t ht
    rw [mul_comm 2 (4*m),pow_mul] at aa
    have ax : a = hilbertX m t := by
      unfold hilbertX
      exact_mod_cast (sq_eq_sq₀ (by positivity) (by positivity)).mp aa
    have gx : g = hilbertG m t := by
      have he := graph_euler (by positivity : 0 ≤ (g : ℤ)) gg
      rw [show 2*(4*m) = 8*m by omega] at he
      unfold hilbertG
      exact_mod_cast he
    rw [← ax,← gx]; exact ⟨ha,hg⟩
  constructor
  · exact realized_of_cone_tail c S.matrix.data.eqX (x ∘ j)
      (source_row_homogeneous (r := embeddingRank m) (d := S.d) c hc S.matrix.left _)
      (hilbertPolyX_eval m) (d := T) (fun t ht => (pair t ht).1) (by unfold hilbertX; positivity)
  · exact realized_of_cone_tail c S.matrix.data.graph (x ∘ j)
      (source_row_homogeneous (r := graphWidth m) (d := S.e) c hc S.matrix.right _)
      (hilbertPolyG_eval m) (d := T) (fun t ht => (pair t ht).2) (by unfold hilbertG; positivity)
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
def marked_tail_chart_betti [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] {d : ℕ}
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
        pieceDimension (coneIdeal c S.matrix.data.eqX (x ∘ j)) t + a =
          chartCount (embeddingRank A.dim) t ∧
        pieceDimension (coneIdeal c S.matrix.data.graph (x ∘ j)) t + g =
          chartCount (graphWidth A.dim) t ∧
        (a : ℤ)^2 = (2*(level A.dim : ℤ)*t)^(2*(4*A.dim)) ∧
        (g : ℤ)^2 = (graphPolarMatrix (2*level A.dim*t)).det^(2*(4*A.dim))) :=
  let idx : Fin S.matrix.p ⊕ (Fin (4*A.dim+4*A.dim+1) × Fin (embeddingRank A.dim)) ≃
      Fin (S.matrix.p + (4*A.dim+4*A.dim+1) * embeddingRank A.dim) :=
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
  let h := marked_realization S (ι₀ ∘ levelCoefficient A.dim)
    (by simp [levelCoefficient]) (idx ∘ Sum.inl) x T seq
  persistent_chart_betti (R := R) (V := V) A hm B P analytic factor identify μ injμ dual adjμ F
    count decideSentence correct heField ref h.1 h.2
end Q473Plus.Effect.RankTables
