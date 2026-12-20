import SearchEffective23Prefix
import SearchEffective23First
namespace Q473Plus.Effect.FiniteProof
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked.ChildTags SearchEffective23Min

theorem windowCode23 (g : ℕ → ℕ → Option RawRequest)
    (h : Computable₂ (fun x v => (g x v).isSome)) :
    Partrec (first (fun x k => windowTest23 (g x) x k)) := by
  have e : (fun x k => windowTest23 (g x) x k) =
      prefixHit (fun x v => (g x v).isSome) := by
    funext x k
    apply Bool.eq_iff_iff.mpr
    rw [windowTest23_iff, prefixHit_spec]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨v,hv,he⟩ := (requestWindow_spec (g x) k b).mp hb
      exact ⟨v,hv,Option.isSome_iff_exists.mpr ⟨b,he⟩⟩
    · rintro ⟨v,hv,he⟩
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp he
      exact ⟨b,(requestWindow_spec (g x) k b).mpr ⟨v,hv,hb⟩⟩
  rw [e]
  exact recursive (prefixHit_computable h)

#print axioms windowCode23
end Q473Plus.Effect.FiniteProof
