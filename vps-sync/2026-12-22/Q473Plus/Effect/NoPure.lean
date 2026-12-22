import Q473Plus.Effect.PersistentChartBetti
import Q473Plus.Effect.HilbertThreeTails
import Q473Plus.Effect.ChartStandard
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.GradedAlgebra.Radical
namespace Q473Plus.Effect.RankTables.StandardChart
open MvPolynomial Module Q473Plus.Effect.Atlas.Query Q473Plus.Effect.Atlas
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Ω : Type} [Field Ω] {r : ℕ}

private theorem mul_first_part (j : Fin 1 × Fin r)
    (f : MvPolynomial (Fin 1 × Fin r) Ω) :
    homogeneousComponent 1 (X j * f) = X j * C (f.coeff 0) := by
  ext m
  rw [coeff_homogeneousComponent,coeff_X_mul',coeff_X_mul']
  by_cases h : j ∈ m.support
  · have hl : Finsupp.single j 1 ≤ m := Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h))
    have deg := congrArg Finsupp.degree (tsub_add_cancel_of_le hl)
    rw [map_add,Finsupp.degree_single] at deg
    have eq : m.degree = 1 ↔ m - Finsupp.single j 1 = 0 := by
      rw [← Finsupp.degree_eq_zero_iff]
      omega
    by_cases he : m.degree = 1
    · simp [h,he,eq.mp he]
    · simp [h,he,Ne.symm (mt eq.mpr he)]
  · simp [h]

private theorem no_const {f : MvPolynomial (Fin 1 × Fin r) Ω} (h : f.coeff 0 = 0) :
    f ∈ Ideal.span (X '' Set.univ : Set (MvPolynomial (Fin 1 × Fin r) Ω)) := by
  apply mem_ideal_span_X_image.mpr
  intro m hm
  by_contra! all
  have : m = 0 := by ext i; exact all i (Set.mem_univ i)
  exact mem_support_iff.mp hm (this ▸ h)

theorem sat_of_radical_coordinate (U : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (hom : U.IsHomogeneous (homogeneousSubmodule _ Ω))
    (rad : U.IsRadical) (ne : ∃ j, X j ∉ U)
    (f : MvPolynomial (Fin 1 × Fin r) Ω) (h : ∀ j, ∃ n : ℕ, X j ^ n * f ∈ U) : f ∈ U := by
  have all (i) : X i * f ∈ U := by
    obtain ⟨n,hn⟩ := h i
    apply rad
    refine ⟨n+1,?_⟩
    rw [mul_pow,pow_succ,pow_succ]
    convert U.mul_mem_left (X i * f ^ n) hn using 1
    ring
  obtain ⟨j,hj⟩ := ne
  have zero : f.coeff 0 = 0 := by
    by_contra nz
    have hf := homogeneousComponent_mem_of_mem hom (all j) 1
    rw [mul_first_part] at hf
    have hu := U.mul_mem_left (C (f.coeff 0)⁻¹) hf
    rw [mul_left_comm,← map_mul,inv_mul_cancel₀ nz,map_one,mul_one] at hu
    exact hj hu
  have span (g) (hg : g ∈ Ideal.span (X '' Set.univ : Set (MvPolynomial (Fin 1 × Fin r) Ω))) :
      g * f ∈ U := by
    induction hg using Submodule.span_induction with
    | mem a ha => obtain ⟨i,_,rfl⟩ := ha; exact all i
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact U.add_mem ha hb
    | smul c a _ ha => rw [smul_eq_mul,mul_assoc]; exact U.mul_mem_left _ ha
  exact rad ⟨2,by rw [pow_two]; exact span f (no_const zero)⟩

theorem coordinate_of_hilbert_tail {H : ℕ → ℕ} {d : ℕ}
    (U : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (tail : hilbertTail U d H) (pos : 0 < H (d+1)) : ∃ j, X j ∉ U := by
  by_contra! all
  have sub : Ideal.span (X '' Set.univ : Set (MvPolynomial (Fin 1 × Fin r) Ω)) ≤ U := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact all i
  have same : (U.restrictScalars Ω ⊓ homogeneousSubmodule (Fin 1 × Fin r) Ω (d+1)) =
      homogeneousSubmodule (Fin 1 × Fin r) Ω (d+1) := by
    apply inf_eq_right.mpr
    intro f hf
    apply sub
    apply no_const
    by_contra ne
    have deg := (show f.IsHomogeneous (d+1) from hf) ne
    simp at deg
  have e := tail (d+1) (by omega)
  obtain ⟨L,_⟩ := chart_standard_basis (Ω := Ω) (fun _ : ℕ => (1:Ω)) 0 rfl r (d+1)
  have dim := L.finrank_eq
  rw [Module.finrank_pi,Fintype.card_fin] at dim
  have eq := congrArg (fun W : Submodule Ω (MvPolynomial (Fin 1 × Fin r) Ω) => finrank Ω ↥W) same
  rw [eq, ← dim] at e
  omega

theorem realized_of_cone_tail {k : Type} [Field k] [Algebra k Ω] {l b : ℕ}
    (c : ℕ → k) (a : Fin l → Formula (ℕ ⊕ Fin b) (Fin 1 × Fin r)) (x : Fin b → Ω)
    (hom : ∀ i, ∃ n, ((a i).poly (familyCoeff c x)).IsHomogeneous n)
    {H : ℕ → ℕ} {p : Polynomial ℚ} {d : ℕ}
    (ev : ∀ n : ℕ, p.eval (n : ℚ) = (H n : ℚ))
    (tail : hilbertTail (coneIdeal c a x) d H) (pos : 0 < H (d+1)) :
    RealizableHilbert Ω r p := by
  have hh : (coneIdeal c a x).IsHomogeneous (homogeneousSubmodule _ Ω) := by
    apply Ideal.IsHomogeneous.radical
    apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    exact hom i
  have ne := coordinate_of_hilbert_tail _ tail pos
  refine ⟨_,?_,hh,sat_of_radical_coordinate _ hh (coneIdeal_radical c a x) ne,d,?_⟩
  · obtain ⟨j,hj⟩ := ne
    exact fun top => hj (top.symm ▸ Submodule.mem_top)
  · intro n hn
    rw [ev]
    exact_mod_cast tail n hn

theorem realized_of_homogeneous_tail {H : ℕ → ℕ} {p : Polynomial ℚ} {d : ℕ}
    (U : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (hom : U.IsHomogeneous (homogeneousSubmodule _ Ω))
    (rad : U.IsRadical)
    (ev : ∀ n : ℕ, p.eval (n : ℚ) = (H n : ℚ))
    (tail : hilbertTail U d H) (pos : 0 < H (d+1)) :
    RealizableHilbert Ω r p := by
  have ne := coordinate_of_hilbert_tail _ tail pos
  refine ⟨_,?_,hom,sat_of_radical_coordinate _ hom rad ne,d,?_⟩
  · obtain ⟨j,hj⟩ := ne
    exact fun top => hj (top.symm ▸ Submodule.mem_top)
  · intro n hn
    rw [ev]
    exact_mod_cast tail n hn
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
attribute [local instance] MvPolynomial.gradedAlgebra
namespace StandardChart
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
theorem realized_without_purity (m T : ℕ)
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
    (radP : P.IsRadical) (radG : G.IsRadical) :
    RealizableHilbert Ω (embeddingRank m) (hilbertPolyX m) ∧
    RealizableHilbert Ω (graphWidth m) (hilbertPolyG m) := by
  obtain ⟨px,_,pg⟩ := hilbert_three_tails m T P D G χ rr seq
  have hl : 0 < level m := by have := level_large m; omega
  constructor
  · exact realized_of_homogeneous_tail P homP radP (hilbertPolyX_eval m) px
      (by unfold hilbertX; positivity)
  · exact realized_of_homogeneous_tail G homG radG (hilbertPolyG_eval m) pg
      (by unfold hilbertG; positivity)
end StandardChart
set_option maxHeartbeats 1500000 in
def radical_chart_betti [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] {d : ℕ}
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
    :=
  let h := realized_without_purity A.dim T U D G χ rr seq homP homG radP radG
  persistent_chart_betti (R := R) (V := V) A hm B P analytic factor identify μ injμ dual adjμ F
    count decideSentence correct heField ref h.1 h.2

theorem polynomial_cone_homogeneous {Ω : Type} [Field Ω] {r l : ℕ}
    (a : Fin l → MvPolynomial (Fin 1 × Fin r) Ω)
    (h : ∀ i, ∃ n, (a i).IsHomogeneous n) :
    (Ideal.span (Set.range a)).radical.IsHomogeneous (homogeneousSubmodule _ Ω) := by
  apply Ideal.IsHomogeneous.radical
  apply Ideal.homogeneous_span
  rintro _ ⟨i,rfl⟩
  exact h i

set_option maxHeartbeats 1500000 in
def equations_tail_chart_betti [SMulCommClass R ℚ V] [FiniteDimensional ℚ R] {d : ℕ}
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
    {l b : ℕ}
    (u : Fin l → MvPolynomial (Fin 1 × Fin (embeddingRank A.dim)) (AlgebraicClosure K))
    (g₀ : Fin b → MvPolynomial (Fin 1 × Fin (graphWidth A.dim)) (AlgebraicClosure K))
    (hu : ∀ i, ∃ n, (u i).IsHomogeneous n) (hg : ∀ i, ∃ n, (g₀ i).IsHomogeneous n)
    (D : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank A.dim)) (AlgebraicClosure K)))
    (χ : ℤ → ℤ)
    (rr : ∀ s : ℤ, 0 < s → 0 ≤ χ s ∧ (χ s)^2 = s^(2*(4*A.dim)))
    (seq : ∀ t ≥ T, ∃ a d g : ℕ,
      pieceDimension (Ideal.span (Set.range u)).radical t + a = chartCount (embeddingRank A.dim) t ∧
      pieceDimension D t + d = chartCount (embeddingRank A.dim) t ∧
      pieceDimension (Ideal.span (Set.range g₀)).radical t + g = chartCount (graphWidth A.dim) t ∧
      (a : ℤ) = χ (2*level A.dim*t) ∧
      (a : ℤ) = χ (2*level A.dim*t-1) + d ∧
      (g : ℤ)^2 = (graphPolarMatrix (2*level A.dim*t)).det^(2*(4*A.dim)))
    :=
  radical_chart_betti (R := R) (V := V) A hm B P analytic factor identify μ injμ dual adjμ F
    count decideSentence correct heField ref T _ D _ χ rr seq
    (polynomial_cone_homogeneous u hu) (polynomial_cone_homogeneous g₀ hg)
    (Ideal.radical_isRadical _) (Ideal.radical_isRadical _)
end Q473Plus.Effect.RankTables
