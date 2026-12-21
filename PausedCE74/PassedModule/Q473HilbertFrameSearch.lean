import Q473HilbertTripleCode
import Q473HilbertFrameCover
import Q473HilbertSearchCode

namespace Q473Plus.Effect.Payload
open Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup
open Atlas RankTables RankTables.StandardChart Polynomial

open Atlas.Query
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

theorem hilbertFrameSearch473 (V : Type) [AddCommGroup V]
    {A S D : Scheme.{0}} (h : A ⟶ S) (d : D ⟶ S)
    (a : pullback h h ⟶ A) (ha : a ≫ h = pullback.fst h h ≫ h)
    (z : S ⟶ A) (hz : z ≫ h = 𝟙 S)
    {L : Type} [Field L] (b : Spec (.of L) ⟶ S)
    (coords : V ≃ HilbertFibre h b)
    (zero : coords 0 = unitPoint z hz b)
    (add : ∀ x y, coords (x + y) = HilbertGroup.sum a ha (coords x) (coords y))
    (e : HilbertFibre h b ≃ HilbertFibre d b)
    (φ : A ⟶ D) (hφ : φ ≫ d = h) (m cutoff : ℕ)
    (hyperplane : ∀ x : HilbertFibre h b,
      (e (multiple a ha z hz x (2*level m))).val = x.val ≫ φ)
    (ambient divisor graph : Polynomial ℤ) (twist : ℕ → ℤ)
    (torsion : ∀ s : ℤ, 0 < s →
      (Nat.card (HilbertTorsion V s) : ℤ) = s^(2*(4*m)))
    (nonneg : ∀ t : ℕ, cutoff < t → 0 ≤ ambient.eval (t : ℤ) ∧ 0 ≤ twist t)
    (seq : ∀ t : ℕ, cutoff < t →
      twist t + divisor.eval (t : ℤ) = ambient.eval (t : ℤ))
    (rrDiv : ∀ t : ℕ, cutoff < t →
      let f := fun x : V => t • coords.symm (e.symm
        ⟨(coords x).val ≫ φ, by rw [Category.assoc, hφ, (coords x).property]⟩)
      (ambient.eval (t : ℤ))^2 = (Nat.card {x : V // f x = 0} : ℤ) ∧
      (twist t)^2 = (Nat.card {x : V // f x - x = 0} : ℤ)) 
    (nonnegGraph : ∀ t : ℕ, cutoff < t → 0 ≤ graph.eval (t : ℤ))
    (rrGraph : ∀ t : ℕ, cutoff < t →
      let f := fun x : V => t • coords.symm (e.symm
        ⟨(coords x).val ≫ φ, by rw [Category.assoc, hφ, (coords x).property]⟩)
      (graph.eval (t : ℤ))^2 = (Nat.card {p : V × V //
        hilbertSegreDual (f p.1, f p.2, f (p.1 + p.2)) = 0} : ℤ)) 
    {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {n r : ℕ} [Encodable (PresentationCode K n)] [DecidableEq L]
    (fallback : PresentationCode K n) (α : K) (field : Coeff)
    (rep : Payload.Represents field α)
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    {U : S.OpenCover.{0}} (F : HilbertReal24Frames h U L K n r orbit)
    (lift : HilbertReal24Frames.LiftAt (U := U) b)
    (v : F.V (pullback h b)) (hv : v ≠ 0)
    (code : Polynomial ℤ × Polynomial ℤ × Polynomial ℤ → Fin r → PresentationCode K n)
    (localHit : ∀ j, F.liftedFrame b lift v j ≠ 0 →
      Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit
        (code (ambient, divisor, graph) j)) (Empty.elim : Empty → ℂ)) :
    ∃ j ∈ F.frameCover473 b lift v, ∃ k i,
      scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit
        (decodeAtlas1113 fallback) k  = Option.some i ∧
      Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit
        (decodeAtlas1113 fallback i) = true ∧
      ∀ l < i, Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit
        (decodeAtlas1113 fallback l) ≠ true := by
  obtain ⟨j,hj⟩ := (F.frameCover473_spec b lift v).mpr hv
  have hs := localHit j (Finset.mem_filter.mp hj).2
  have eq := hilbertTripleSearchInput V h d a ha z hz b coords zero add e φ hφ
    m cutoff hyperplane ambient divisor graph twist torsion nonneg seq rrDiv
    nonnegGraph rrGraph code
  rw [eq] at hs
  exact ⟨j,hj,searchCode1113 fallback α field rep valid orbit _ hs⟩

#print axioms hilbertFrameSearch473
end Q473Plus.Effect.Payload
