import CommonPairExtension
namespace Q473Plus.Effect.Atlas.Query
open Payload
variable {K : Type} [Field K] [Algebra K ℂ] {b c : ℕ}
set_option maxHeartbeats 3500000
theorem markedAtlasExtension (E : Fin b → List (Formula ℂ (Fin b)))
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c))) (z : Fin c → ℂ)
    (spec : ∀ k, (T k).map (specializeGraphParameter z) = E k)
    (j : Fin b) (x w : Fin b → ℂ) (i : Fin b)
    (hx : ∀ p ∈ E j, chartExpression x p = 0)
    (hw : ∀ p ∈ E j, chartExpression w p = 0) (hne : x i ≠ w i) :
    ∃ (v : Fin (c+(b+b)) → ℂ) (l r : Fin b → Fin (c+(b+b))),
      let f := (Fin.castAdd (b+b) : Fin c → Fin (c+(b+b)))
      let S := fun k => (T k).map (fun p => p.relabel (Sum.map id f))
      v ∘ f = z ∧ (∀ k, (S k).map (specializeGraphParameter v) = E k) ∧
        holds id (markedPair (S j) l r i) v := by
  obtain ⟨v,l,r,a,h⟩ := pairExtension (T j) z x w i (by rw [spec]; exact hx)
    (by rw [spec]; exact hw) hne
  refine ⟨v,l,r,a,?_,h⟩
  intro k
  rw [specializeGraphParameter_relabel_list,a,spec]
#print axioms markedAtlasExtension
end Q473Plus.Effect.Atlas.Query
