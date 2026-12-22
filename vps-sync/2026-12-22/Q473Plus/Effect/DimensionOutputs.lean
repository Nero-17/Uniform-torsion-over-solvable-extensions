import Q473Plus.Effect.ActiveOutputs
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank


open Q473.Polar Coleman Matrix
open Q473Plus.Effect.Atlas

def dimensionOrbit {R : ℕ → Type} (one : ∀ m, R m) (p : ℕ → ℕ)
    (valid : ∀ m, Query (R m) (Fin (p m)))
    (orbit : ∀ m, Query (R m) (Fin (p m) ⊕ Fin (p m)))
    (solver : ∀ m, Query (R m) Empty → Bool) (m : ℕ) (D : PresentationCode (R m) (p m)) : Bool :=
  if 0 < m ∧ 8 ∣ m then Query.checkOrbit (solver m) (one m) (valid m) (orbit m) D else true

theorem dimension_witness {R k : ℕ → Type} [∀ m, Encodable (R m)] [∀ m, Field (k m)]
    (c : ∀ m, R m → k m) (one : ∀ m, R m) (p : ℕ → ℕ)
    (valid : ∀ m, Query (R m) (Fin (p m)))
    (orbit : ∀ m, Query (R m) (Fin (p m) ⊕ Fin (p m)))
    (decideSentence : ∀ m, Query (R m) Empty → Bool)
    (correct : ∀ m (Ω : Type) [Field Ω] [Algebra (k m) Ω] [IsAlgClosed Ω],
      ∀ q, decideSentence m q = true ↔ Query.holds (c m) q (Empty.elim : Empty → Ω))
    (models : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4)
        (ι : k W.variety.dim →+* AlgebraicClosure j.K)
        (test : Query (R W.variety.dim) Empty → Bool)
        (_ : ∀ q, test q = true ↔ Query.holds (ι ∘ c W.variety.dim) q (Empty.elim : Empty → AlgebraicClosure j.K))
        (h : ∃ D, Query.checkOrbit test (one W.variety.dim) (valid W.variety.dim) (orbit W.variety.dim) D = true),
        markedHomology W.variety (presentationBound (one W.variety.dim)
          (Query.checkOrbit test (one W.variety.dim) (valid W.variety.dim) (orbit W.variety.dim)) h W.variety.dim b)) 
    (samples : ∀ n : ℕ, 0 < n → ∃ a b, ∃ j : ProductEntry a b, j.variety.dim = n) :
    ∀ m, ∃ D, dimensionOrbit one p valid orbit decideSentence m D = true := by
  intro m
  by_cases hm : 0 < m ∧ 8 ∣ m
  · obtain ⟨n,hn⟩ := hm.2
    obtain ⟨a,b,j,hj⟩ := samples n (by omega)
    obtain ⟨B,hB,P,W,ι,test,ht,⟨D,hD⟩,_⟩ := models a b j (by omega)
    have dim : m = W.variety.dim := by rw [W.dim,P.dim,hB]; omega
    rw [dim] at hm ⊢
    let _ : Algebra (k W.variety.dim) (AlgebraicClosure j.K) := ι.toAlgebra
    refine ⟨D,?_⟩
    rw [dimensionOrbit, ite_eq_left hm]
    exact (Query.checkOrbit_common_field (ι ∘ c W.variety.dim) (c W.variety.dim) (Ω := AlgebraicClosure j.K)
      (fun _ => rfl) test (decideSentence W.variety.dim) ht (correct W.variety.dim (AlgebraicClosure j.K))
      (one W.variety.dim) (valid W.variety.dim) (orbit W.variety.dim) D).mp hD
  · exact ⟨decodePresentation (one m) 0, by simp [dimensionOrbit,hm]⟩

def dimensionCount {R k : ℕ → Type} [∀ m, Encodable (R m)] [∀ m, Field (k m)]
    (c : ∀ m, R m → k m) (one : ∀ m, R m) (p : ℕ → ℕ)
    (valid : ∀ m, Query (R m) (Fin (p m)))
    (orbit : ∀ m, Query (R m) (Fin (p m) ⊕ Fin (p m)))
    (decideSentence : ∀ m, Query (R m) Empty → Bool)
    (correct : ∀ m (Ω : Type) [Field Ω] [Algebra (k m) Ω] [IsAlgClosed Ω],
      ∀ q, decideSentence m q = true ↔ Query.holds (c m) q (Empty.elim : Empty → Ω))
    (models : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4)
        (ι : k W.variety.dim →+* AlgebraicClosure j.K)
        (test : Query (R W.variety.dim) Empty → Bool)
        (_ : ∀ q, test q = true ↔ Query.holds (ι ∘ c W.variety.dim) q (Empty.elim : Empty → AlgebraicClosure j.K))
        (h : ∃ D, Query.checkOrbit test (one W.variety.dim) (valid W.variety.dim) (orbit W.variety.dim) D = true),
        markedHomology W.variety (presentationBound (one W.variety.dim)
          (Query.checkOrbit test (one W.variety.dim) (valid W.variety.dim) (orbit W.variety.dim)) h W.variety.dim b)) 
    (samples : ∀ n : ℕ, 0 < n → ∃ a b, ∃ j : ProductEntry a b, j.variety.dim = n)
    (m d : ℕ) : ℕ :=
  presentationBound (one m) (dimensionOrbit one p valid orbit decideSentence m)
    (dimension_witness c one p valid orbit decideSentence correct models samples m) m d

theorem dimension_positive {R k : ℕ → Type} [∀ m, Encodable (R m)] [∀ m, Field (k m)]
    (c : ∀ m, R m → k m) (one : ∀ m, R m) (p : ℕ → ℕ)
    (valid : ∀ m, Query (R m) (Fin (p m)))
    (orbit : ∀ m, Query (R m) (Fin (p m) ⊕ Fin (p m)))
    (decideSentence : ∀ m, Query (R m) Empty → Bool)
    (correct : ∀ m (Ω : Type) [Field Ω] [Algebra (k m) Ω] [IsAlgClosed Ω],
      ∀ q, decideSentence m q = true ↔ Query.holds (c m) q (Empty.elim : Empty → Ω))
    (models : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4)
        (ι : k W.variety.dim →+* AlgebraicClosure j.K)
        (test : Query (R W.variety.dim) Empty → Bool)
        (_ : ∀ q, test q = true ↔ Query.holds (ι ∘ c W.variety.dim) q (Empty.elim : Empty → AlgebraicClosure j.K))
        (h : ∃ D, Query.checkOrbit test (one W.variety.dim) (valid W.variety.dim) (orbit W.variety.dim) D = true),
        markedHomology W.variety (presentationBound (one W.variety.dim)
          (Query.checkOrbit test (one W.variety.dim) (valid W.variety.dim) (orbit W.variety.dim)) h W.variety.dim b)) 
    (samples : ∀ n : ℕ, 0 < n → ∃ a b, ∃ j : ProductEntry a b, j.variety.dim = n)
    : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (dimensionCount c one p valid orbit decideSentence correct models samples W.variety.dim b) := by
    intro a b j hj
    obtain ⟨B,hB,P,W,ι,test,ht,h,marked⟩ := models a b j hj
    let _ : Algebra (k W.variety.dim) (AlgebraicClosure j.K) := ι.toAlgebra
    refine ⟨B,hB,P,W,?_⟩
    have eq : Query.checkOrbit test (one W.variety.dim) (valid W.variety.dim) (orbit W.variety.dim) =
        dimensionOrbit one p valid orbit decideSentence W.variety.dim := by
      funext D
      apply Bool.eq_iff_iff.mpr
      have hm : 0 < W.variety.dim ∧ 8 ∣ W.variety.dim := by
        rw [W.dim,P.dim,hB]
        exact ⟨by omega, j.variety.dim, by omega⟩
      rw [dimensionOrbit, ite_eq_left hm]
      exact Query.checkOrbit_common_field (ι ∘ c W.variety.dim) (c W.variety.dim) (Ω := AlgebraicClosure j.K)
        (fun _ => rfl) test (decideSentence W.variety.dim) ht (correct W.variety.dim (AlgebraicClosure j.K))
        (one W.variety.dim) (valid W.variety.dim) (orbit W.variety.dim) D
    unfold dimensionCount
    have transport (u v : PresentationCode (R W.variety.dim) (p W.variety.dim) → Bool)
        (hu : ∃ x, u x = true) (hv : ∃ x, v x = true) (e : u = v) :
        presentationBound (one W.variety.dim) u hu W.variety.dim b =
        presentationBound (one W.variety.dim) v hv W.variety.dim b := by subst v; rfl
    rw [← transport _ _ h (dimension_witness c one p valid orbit decideSentence correct models samples W.variety.dim) eq]
    exact marked

theorem dimension_outputs {R k : ℕ → Type} [∀ m, Encodable (R m)] [∀ m, Field (k m)]
    (c : ∀ m, R m → k m) (one : ∀ m, R m) (p : ℕ → ℕ)
    (valid : ∀ m, Query (R m) (Fin (p m)))
    (orbit : ∀ m, Query (R m) (Fin (p m) ⊕ Fin (p m)))
    (decideSentence : ∀ m, Query (R m) Empty → Bool)
    (correct : ∀ m (Ω : Type) [Field Ω] [Algebra (k m) Ω] [IsAlgClosed Ω],
      ∀ q, decideSentence m q = true ↔ Query.holds (c m) q (Empty.elim : Empty → Ω))
    (models : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4)
        (ι : k W.variety.dim →+* AlgebraicClosure j.K)
        (test : Query (R W.variety.dim) Empty → Bool)
        (_ : ∀ q, test q = true ↔ Query.holds (ι ∘ c W.variety.dim) q (Empty.elim : Empty → AlgebraicClosure j.K))
        (h : ∃ D, Query.checkOrbit test (one W.variety.dim) (valid W.variety.dim) (orbit W.variety.dim) D = true),
        markedHomology W.variety (presentationBound (one W.variety.dim)
          (Query.checkOrbit test (one W.variety.dim) (valid W.variety.dim) (orbit W.variety.dim)) h W.variety.dim b)) 
    (samples : ∀ n : ℕ, 0 < n → ∃ a b, ∃ j : ProductEntry a b, j.variety.dim = n)
    (levi : LeviReference) (white : WhiteheadReference) (mb : SectionTheorem)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (cube : CubeMinimaReference)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p)
    (g d : ℕ) :
    let count := dimensionCount c one p valid orbit decideSentence correct models samples
    (∀ j : ProductEntry g d,
    ∃ k ≤ (colemanFamily count g d).sup Sigma.fst,
      ∃ E : Coordinates (1 : productOrder j) k,
        regularCoefficients E ∈ tableSlice (colemanFamily count g d) k ∧
        (tableTrace (regularCoefficients E)).det.natAbs ≤ colemanDisc count g d ∧
        ∀ n, ∀ f : productOrder j →+* Matrix (Fin n) (Fin n) ℤ,
          (Matrix.of fun i l => (f (basisElement E i) * f (basisElement E l)).trace).det.natAbs ≤
            catalogDisc ((colemanFamily count g d).sup Sigma.fst) n
              (tableSlice (colemanFamily count g d))) ∧
    (∀ {K : Type} [Field K] [NumberField K], MilneKInverse K → Module.finrank ℚ K ≤ d →
       ∀ {A B : AbelianVariety K}, BinaryProduct A B → A.dim ≤ g → B.dim ≤ g →
       ∀ f : GroundMap A B, Function.Surjective f.pts → ∀ [Finite f.pts.ker],
    (∃ t : GroundMap A B, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound (fourthRank (fun m _ => 4*m^2) (2*g) d)
        g (fourthTables (metricTables count) (2*g) d)) ∧
    (∃ t : GroundMap B A, Function.Surjective t.pts ∧ Finite t.pts.ker ∧
      Nat.card t.pts.ker ≤ candidateBound (fourthRank (fun m _ => 4*m^2) (2*g) d)
        g (fourthTables (metricTables count) (2*g) d))) ∧
    ∀ i : Member g d,
    let theory := decomposition_of_references levi white
    let rank := fourthRank (fun m _ => 4*m^2)
    let tables := fourthTables (metricTables count)
    let families := fun a b => cornerCatalog (rank a b) (tables a b)
    let ranks := fun a b => (families a b).sup Sigma.fst
    let slices := fun a b => tableSlice (families a b)
    let D := catalogDisc (ranks g (d * 3 ^ ((2*g)^4))) (2*g) (slices g (d * 3 ^ ((2*g)^4)))
    let C := catalogDegree (fun a b => ranks (2*a) b) (fun a b => slices (2*a) b)
    (∀ x : i.variety.fieldPoints (solvableClosure i.K), 0 < addOrderOf x →
      ∀ p : ℕ, p.Prime → p ∣ addOrderOf x → p ≤ Q473Plus.Lie.primeCutoff C D g d) ∧
    ∀ h, Finite ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ∧
      Nat.card ↥(i.variety.fieldTorsion (solvableLayer i.K h)) ≤
        layerBound theory mb C D g d h ∧
      layerBound theory mb C D g d h ≤
        2^(growthCoefficient theory mb C D g d * 2^h) := by
  intro count
  have pos := dimension_positive c one p valid orbit decideSentence correct models samples
  refine ⟨coleman_catalog analytic ss count pos cube, ?_, ?_⟩
  · intro K _ _ milne hd A B P ha hb f hf hfin
    exact marked_isogeny_both ss analytic cube count pos milne hd P ha hb f hf
  · exact cube_torsion levi white mb analytic ss poincare quotients count pos cube ref

end Q473Plus.Effect.RankTables
