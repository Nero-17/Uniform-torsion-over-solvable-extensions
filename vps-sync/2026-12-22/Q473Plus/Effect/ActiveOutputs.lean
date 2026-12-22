import Q473Plus.Effect.OrbitUniform
import Q473Plus.Effect.ColemanCatalog
import Q473Plus.Effect.BothIsogenies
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

def activeOrbit {R : Type} (one : R) (p : ℕ → ℕ)
    (valid : ∀ m, Query R (Fin (p m)))
    (orbit : ∀ m, Query R (Fin (p m) ⊕ Fin (p m)))
    (solver : Query R Empty → Bool) (m : ℕ) (D : PresentationCode R (p m)) : Bool :=
  if 0 < m ∧ 8 ∣ m then Query.checkOrbit solver one (valid m) (orbit m) D else true

theorem samples_from_elliptic {F : Type} [Field F] [NumberField F]
    (E : AbelianVariety F) (dim : E.dim = 1)
    (powers : ∀ n : ℕ, 0 < n → Nonempty (FinitePower E n)) :
    ∀ n : ℕ, 0 < n → ∃ a b, ∃ j : ProductEntry a b, j.variety.dim = n := by
  intro n hn
  obtain ⟨W⟩ := powers n hn
  have h : W.variety.dim = n := by simp [W.dim,dim]
  exact ⟨n,Module.finrank ℚ F,⟨F,W.variety,h.le,le_rfl⟩,h⟩

theorem active_witness {R k : Type} [Encodable R] [Field k]
    (c : R → k) (one : R) (p : ℕ → ℕ)
    (valid : ∀ m, Query R (Fin (p m)))
    (orbit : ∀ m, Query R (Fin (p m) ⊕ Fin (p m)))
    (decideSentence : Query R Empty → Bool)
    (correct : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω],
      ∀ q, decideSentence q = true ↔ Query.holds c q (Empty.elim : Empty → Ω))
    (models : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4)
        (ι : k →+* AlgebraicClosure j.K)
        (test : Query R Empty → Bool)
        (_ : ∀ q, test q = true ↔ Query.holds (ι ∘ c) q (Empty.elim : Empty → AlgebraicClosure j.K))
        (h : ∃ D, Query.checkOrbit test one (valid W.variety.dim) (orbit W.variety.dim) D = true),
        markedHomology W.variety (presentationBound one
          (Query.checkOrbit test one (valid W.variety.dim) (orbit W.variety.dim)) h W.variety.dim b)) 
    (samples : ∀ n : ℕ, 0 < n → ∃ a b, ∃ j : ProductEntry a b, j.variety.dim = n) :
    ∀ m, ∃ D, activeOrbit one p valid orbit decideSentence m D = true := by
  intro m
  by_cases hm : 0 < m ∧ 8 ∣ m
  · obtain ⟨n,hn⟩ := hm.2
    obtain ⟨a,b,j,hj⟩ := samples n (by omega)
    obtain ⟨B,hB,P,W,ι,test,ht,⟨D,hD⟩,_⟩ := models a b j (by omega)
    have dim : m = W.variety.dim := by rw [W.dim,P.dim,hB]; omega
    rw [dim] at hm ⊢
    let _ : Algebra k (AlgebraicClosure j.K) := ι.toAlgebra
    refine ⟨D,?_⟩
    rw [activeOrbit, ite_eq_left hm]
    exact (Query.checkOrbit_common_field (ι ∘ c) c (Ω := AlgebraicClosure j.K)
      (fun _ => rfl) test decideSentence ht (correct (AlgebraicClosure j.K))
      one (valid W.variety.dim) (orbit W.variety.dim) D).mp hD
  · exact ⟨decodePresentation one 0, by simp [activeOrbit,hm]⟩

theorem active_outputs {R k : Type} [Encodable R] [Field k]
    (c : R → k) (one : R) (p : ℕ → ℕ)
    (valid : ∀ m, Query R (Fin (p m)))
    (orbit : ∀ m, Query R (Fin (p m) ⊕ Fin (p m)))
    (decideSentence : Query R Empty → Bool)
    (correct : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω],
      ∀ q, decideSentence q = true ↔ Query.holds c q (Empty.elim : Empty → Ω))
    (models : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4)
        (ι : k →+* AlgebraicClosure j.K)
        (test : Query R Empty → Bool)
        (_ : ∀ q, test q = true ↔ Query.holds (ι ∘ c) q (Empty.elim : Empty → AlgebraicClosure j.K))
        (h : ∃ D, Query.checkOrbit test one (valid W.variety.dim) (orbit W.variety.dim) D = true),
        markedHomology W.variety (presentationBound one
          (Query.checkOrbit test one (valid W.variety.dim) (orbit W.variety.dim)) h W.variety.dim b)) 
    (samples : ∀ n : ℕ, 0 < n → ∃ a b, ∃ j : ProductEntry a b, j.variety.dim = n)
    (levi : LeviReference) (white : WhiteheadReference) (mb : SectionTheorem)
    (analytic : GeometricUniformisation) (ss : GroundSemisimplicity)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (cube : CubeMinimaReference)
    (ref : ∀ p : ℕ, [Fact p.Prime] → FreeLieReferences p)
    (g d : ℕ) :
    let count := uniformPresentationCount one p
      (activeOrbit one p valid orbit decideSentence)
      (active_witness c one p valid orbit decideSentence correct models samples)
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
  have pos :     ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (count W.variety.dim b) := by
    unfold count
    apply presentation_positive
    intro a b j hj
    obtain ⟨B,hB,P,W,ι,test,ht,h,marked⟩ := models a b j hj
    let _ : Algebra k (AlgebraicClosure j.K) := ι.toAlgebra
    refine ⟨B,hB,P,W,_,h,?_,marked⟩
    intro D
    have hm : 0 < W.variety.dim ∧ 8 ∣ W.variety.dim := by
      rw [W.dim,P.dim,hB]
      exact ⟨by omega, j.variety.dim, by omega⟩
    rw [activeOrbit, ite_eq_left hm]
    exact Query.checkOrbit_common_field (ι ∘ c) c (Ω := AlgebraicClosure j.K)
      (fun _ => rfl) test decideSentence ht (correct (AlgebraicClosure j.K))
      one (valid W.variety.dim) (orbit W.variety.dim) D
  refine ⟨coleman_catalog analytic ss count pos cube, ?_, ?_⟩
  · intro K _ _ milne hd A B P ha hb f hf hfin
    exact marked_isogeny_both ss analytic cube count pos milne hd P ha hb f hf
  · exact cube_torsion levi white mb analytic ss poincare quotients count pos cube ref

end Q473Plus.Effect.RankTables
