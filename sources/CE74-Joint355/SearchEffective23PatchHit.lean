import SearchEffective23PatchCode

namespace SearchEffective23Min
open Q473Plus.Effect.Payload

variable {l : ℕ → ℕ} (sizes : ∀ x, Fin (l x) → ℕ)

theorem numberedPatchSearch (lengths : ℕ → ℕ → ℕ)
    (hl : Computable l) (hc : Computable₂ lengths)
    (hs : ∀ x (i : Fin (l x)), lengths x i.val = sizes x i) :
    Partrec (first (patchTest sizes)) := by
  apply patchSearch
  apply patchTest_computable
  have lt : Computable₂ (fun a b : ℕ => decide (a < b)) :=
    Primrec₂.to_comp Primrec.nat_lt.decide
  have e : rowLength sizes =
      fun x i => cond (decide (i < l x)) (lengths x i) 0 := by
    funext x i
    by_cases hi : i < l x
    · simp [rowLength, hi]
      exact (hs x ⟨i,hi⟩).symm
    · simp [rowLength, hi]
  rw [e]
  exact Computable.cond (lt.comp Computable.snd (hl.comp Computable.fst))
    hc (Computable.const 0)

theorem numberedPatchResult {I : Type} (x t : ℕ) (d : Fin (l x) ≃ I)
    (r : I → ℕ) (hs : sizes x = fun i => r (d i))
    (h : Nonempty (Σ i, Fin (r i))) (ht : t ∈ first (patchTest sizes) x) :
    (Encodable.decode t).map (patchEquiv d r) = some (firstPatch d r h) := by
  have result : ∀ ne : Nonempty (Σ i, Fin (sizes x i)),
      Encodable.decode t = some (firstPatchCode (sizes x) ne) :=
    fun ne => patchResult sizes x t ne ht
  rw [hs] at result
  rw [result (h.map (patchEquiv d r).symm), Option.map_some, firstPatchCode_eq d r h]

end SearchEffective23Min
