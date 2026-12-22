import Q473Plus.Effect.CommonField
import Q473Plus.Effect.PresentationPositive

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Main Q473Plus.Effect.Atlas

theorem orbit_uniform_positive {R k : Type} [Encodable R] [Field k]
    (c : R → k) (one : R) (p : ℕ → ℕ)
    (valid : ∀ m, Query R (Fin (p m)))
    (orbit : ∀ m, Query R (Fin (p m) ⊕ Fin (p m)))
    (decideSentence : Query R Empty → Bool)
    (correct : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω],
      ∀ q, decideSentence q = true ↔ Query.holds c q (Empty.elim : Empty → Ω))
    (witness : ∀ m, ∃ D, Query.checkOrbit decideSentence one (valid m) (orbit m) D = true)
    (models : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4)
        (ι : k →+* AlgebraicClosure j.K)
        (test : Query R Empty → Bool)
        (_ : ∀ q, test q = true ↔ Query.holds (ι ∘ c) q (Empty.elim : Empty → AlgebraicClosure j.K))
        (h : ∃ D, Query.checkOrbit test one (valid W.variety.dim) (orbit W.variety.dim) D = true),
        markedHomology W.variety (presentationBound one
          (Query.checkOrbit test one (valid W.variety.dim) (orbit W.variety.dim)) h W.variety.dim b)) :
    ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (uniformPresentationCount one p
          (fun m => Query.checkOrbit decideSentence one (valid m) (orbit m)) witness W.variety.dim b) := by
  apply presentation_positive
  intro a b j hj
  obtain ⟨B,hB,P,W,ι,test,ht,h,marked⟩ := models a b j hj
  letI : Algebra k (AlgebraicClosure j.K) := ι.toAlgebra
  refine ⟨B,hB,P,W,_,h,?_,marked⟩
  intro D
  exact Query.checkOrbit_common_field (ι ∘ c) c (Ω := AlgebraicClosure j.K)
    (fun _ => rfl) test decideSentence ht (correct (AlgebraicClosure j.K))
    one (valid W.variety.dim) (orbit W.variety.dim) D

end Q473Plus.Effect.RankTables
