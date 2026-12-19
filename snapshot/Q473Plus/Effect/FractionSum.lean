import Q473Plus.Effect.FractionArithmetic

namespace Q473Plus.Effect.Payload.FractionPair
open Atlas
variable {K S : Type} [Field K] [Field S] [Algebra K S] {n : ℕ}
variable {I : Type} [Fintype I] [Encodable I]

def sumCode (f : I → FractionPair K n) : FractionPair K n :=
  letI := LinearOrder.lift' Encodable.encode (Encodable.encode_injective (α := I))
  (Finset.univ.sort (· ≤ ·)).foldr (fun i p => add (f i) p) (coeff 0)

theorem sumCode_rep {v : Fin n → S} {f : I → FractionPair K n} {g : I → S}
    (h : ∀ i, representsFraction v (f i) (g i)) :
    representsFraction v (sumCode f) (∑ i, g i) := by
  let _ := LinearOrder.lift' Encodable.encode (Encodable.encode_injective (α := I))
  have aux (l : List I) : representsFraction v
      (l.foldr (fun i p => add (f i) p) (coeff 0)) (l.map g).sum := by
    induction l with
    | nil => simpa only [List.map_nil, List.sum_nil, List.foldr_nil, map_zero] using coeff_rep v (0 : K)
    | cons i l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact add_rep (h i) ih
  have hs := aux (Finset.univ.sort (· ≤ ·))
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset] at hs
  exact hs

end Q473Plus.Effect.Payload.FractionPair
