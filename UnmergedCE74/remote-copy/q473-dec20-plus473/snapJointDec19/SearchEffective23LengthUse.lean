import SearchEffective23Length
import SearchEffective23PatchHit

namespace SearchEffective23Min
open Q473Plus.Effect.Payload

def encodedSizes (x : ℕ) (i : Fin (encodedLengths x).length) : ℕ :=
  (encodedLengths x).getD i.val 0

theorem encodedSearch : Partrec (first (patchTest encodedSizes)) :=
  numberedPatchSearch encodedSizes (fun x i => (encodedLengths x).getD i 0)
    (Primrec.list_length.comp encodedLengths_prim).to_comp
    encodedLookup_prim.to_comp (fun _ _ => rfl)

theorem encodedSearchResult {I : Type} (x t : ℕ)
    (d : Fin (encodedLengths x).length ≃ I) (r : I → ℕ)
    (hs : ∀ i, (encodedLengths x).getD i.val 0 = r (d i))
    (h : Nonempty (Σ i, Fin (r i))) (ht : t ∈ first (patchTest encodedSizes) x) :
    (Encodable.decode t).map (patchEquiv d r) = some (firstPatch d r h) :=
  numberedPatchResult encodedSizes x t d r (funext hs) h ht

end SearchEffective23Min
