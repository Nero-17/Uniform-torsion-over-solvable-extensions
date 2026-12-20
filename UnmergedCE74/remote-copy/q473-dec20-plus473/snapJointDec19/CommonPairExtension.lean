import CommonMarkedPair
import AtlasSourceCertified
namespace Q473Plus.Effect.Atlas.Query
open Payload
variable {K : Type} [Field K] [Algebra K ℂ] {b c : ℕ}

theorem pairExtension (T : List (Formula K (Fin b ⊕ Fin c))) (z : Fin c → ℂ)
    (x w : Fin b → ℂ) (i : Fin b)
    (hx : ∀ p ∈ T.map (specializeGraphParameter z), chartExpression x p = 0)
    (hw : ∀ p ∈ T.map (specializeGraphParameter z), chartExpression w p = 0)
    (hne : x i ≠ w i) :
    ∃ (v : Fin (c+(b+b)) → ℂ) (l r : Fin b → Fin (c+(b+b))),
      v ∘ Fin.castAdd (b+b) = z ∧
      holds id (markedPair (T.map (fun p => p.relabel (Sum.map id (Fin.castAdd (b+b))))) l r i) v := by
  let v := Fin.append z (Fin.append x w)
  let l := Fin.natAdd c ∘ (Fin.castAdd b : Fin b → Fin (b+b))
  let r := Fin.natAdd c ∘ (Fin.natAdd b : Fin b → Fin (b+b))
  have a : v ∘ Fin.castAdd (b+b) = z := by funext k; simp [v]
  have e : v ∘ l = x := by funext k; simp [v,l]
  have f : v ∘ r = w := by funext k; simp only [v,r,Function.comp_apply,Fin.append_right]
  refine ⟨v,l,r,a,?_⟩
  have hv : algebraMap ℂ ℂ ∘ v = v := by funext k; rfl
  rw [← hv, markedPair_spec (L := ℂ) (Ω := ℂ), specializeGraphParameter_relabel_list, a]
  refine ⟨by rw [e]; exact hx, by rw [f]; exact hw, ?_⟩
  change (v ∘ l) i ≠ (v ∘ r) i
  rwa [e,f]
#print axioms pairExtension
end Q473Plus.Effect.Atlas.Query


