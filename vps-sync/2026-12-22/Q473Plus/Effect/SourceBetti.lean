import Q473Plus.Effect.HilbertThreeTails
import Q473Plus.Effect.ChartStandard
import Q473Plus.Effect.PersistentChartBetti
import Q473Plus.Effect.StdPureSaturated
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
open Q473Plus.Effect.Atlas.Query
attribute [local instance] MvPolynomial.gradedAlgebra

theorem realized_of_pure_tail {Ω : Type} [Field Ω] {r a : ℕ}
    {U : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)}
    {H : ℕ → ℕ} {p : Polynomial ℚ} (ha : 0 < a)
    (ev : ∀ n : ℕ, p.eval (n : ℚ) = (H n : ℚ))
    (hom : U.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin r) Ω))
    (rad : U.IsRadical) (pure : pureCone U a)
    (tail : ∃ d, hilbertTail U d H) (pos : ∀ n : ℕ, 0 < n → 0 < H n) :
    RealizableHilbert Ω r p := by
  obtain ⟨d,hd⟩ := tail
  refine ⟨U,?_,hom,pureCone_saturated U pure ha rad,d,?_⟩
  · intro top
    have e := hd (d+1) (by omega)
    rw [top] at e
    have hp := pos (d+1) (by omega)
    obtain ⟨L,_⟩ := chart_standard_basis (Ω := Ω) (fun _ : ℕ => (1:Ω)) 0 rfl r (d+1)
    have dim := L.finrank_eq
    rw [Module.finrank_pi,Fintype.card_fin] at dim
    have same : ((⊤ : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)).restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin r) Ω (d+1)) = homogeneousSubmodule (Fin 1 × Fin r) Ω (d+1) := top_inf_eq _
    have eq := congrArg (fun W : Submodule Ω (MvPolynomial (Fin 1 × Fin r) Ω) => finrank Ω ↥W) same
    rw [eq, ← dim] at e
    omega
  · intro n hn
    rw [ev]
    exact_mod_cast hd n hn
open Q473Plus.Effect.Payload
namespace StandardChart
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
set_option maxHeartbeats 1600000 in
theorem realized_three_tails (m T : ℕ)
    (P D : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω))
    (G : Ideal (MvPolynomial (Fin 1 × Fin (graphWidth m)) Ω))
    (χ : ℤ → ℤ)
    (rr : ∀ s : ℤ, 0 < s → 0 ≤ χ s ∧ (χ s)^2 = s^(2*(4*m)))
    (seq : ∀ t ≥ T, ∃ a d g : ℕ,
      pieceDimension P t + a = chartCount (embeddingRank m) t ∧
      pieceDimension D t + d = chartCount (embeddingRank m) t ∧
      pieceDimension G t + g = chartCount (graphWidth m) t ∧
      (a : ℤ) = χ (2*level m*t) ∧
      (a : ℤ) = χ (2*level m*t-1) + d ∧
      (g : ℤ)^2 = (graphPolarMatrix (2*level m*t)).det^(2*(4*m)))
    (homP : P.IsHomogeneous (homogeneousSubmodule _ Ω))
    (homG : G.IsHomogeneous (homogeneousSubmodule _ Ω))
    (radP : P.IsRadical) (radG : G.IsRadical)
    (pureP : pureCone P (4*m+1)) (pureG : pureCone G (8*m+1)) :
    RealizableHilbert Ω (embeddingRank m) (hilbertPolyX m) ∧
    RealizableHilbert Ω (graphWidth m) (hilbertPolyG m) := by
  obtain ⟨px,_,pg⟩ := hilbert_three_tails m T P D G χ rr seq
  have hl : 0 < level m := by have := level_large m; omega
  constructor
  · exact realized_of_pure_tail (Nat.succ_pos _) (hilbertPolyX_eval m) homP radP pureP
      ⟨_,px⟩ (fun n hn => by unfold hilbertX; positivity)
  · exact realized_of_pure_tail (Nat.succ_pos _) (hilbertPolyG_eval m) homG radG pureG
      ⟨_,pg⟩ (fun n hn => by unfold hilbertG; positivity)
end StandardChart
set_option maxHeartbeats 1500000 in
def tail_chart_betti [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] {d : ℕ}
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
    (T : ℕ)
    (U D : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank A.dim)) (AlgebraicClosure K)))
    (G : Ideal (MvPolynomial (Fin 1 × Fin (graphWidth A.dim)) (AlgebraicClosure K)))
    (χ : ℤ → ℤ)
    (rr : ∀ s : ℤ, 0 < s → 0 ≤ χ s ∧ (χ s)^2 = s^(2*(4*A.dim)))
    (seq : ∀ t ≥ T, ∃ a d g : ℕ,
      pieceDimension U t + a = chartCount (embeddingRank A.dim) t ∧
      pieceDimension D t + d = chartCount (embeddingRank A.dim) t ∧
      pieceDimension G t + g = chartCount (graphWidth A.dim) t ∧
      (a : ℤ) = χ (2*level A.dim*t) ∧
      (a : ℤ) = χ (2*level A.dim*t-1) + d ∧
      (g : ℤ)^2 = (graphPolarMatrix (2*level A.dim*t)).det^(2*(4*A.dim)))
    (homP : U.IsHomogeneous (homogeneousSubmodule _ (AlgebraicClosure K)))
    (homG : G.IsHomogeneous (homogeneousSubmodule _ (AlgebraicClosure K)))
    (radP : U.IsRadical) (radG : G.IsRadical)
    (pureP : pureCone U (4*A.dim+1)) (pureG : pureCone G (8*A.dim+1))
    :=
  let h := realized_three_tails A.dim T U D G χ rr seq homP homG radP radG pureP pureG
  persistent_chart_betti (R := R) (V := V) A hm B P analytic factor identify μ injμ dual adjμ F
    count decideSentence correct heField ref h.1 h.2
end Q473Plus.Effect.RankTables
