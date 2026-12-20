import SearchProgramCodec
import SearchProgramCount

namespace Q473Plus.Effect.FiniteProof
open Machine
variable {α I : Type} [DecidableEq α]
    (root : I → ℕ → α) (parse : I → ℕ → ℕ → Option (α × List (Strata α)))
    (D : ℕ)
    (halt : ∀ i e, 1 ≤ e → e ≤ D → CanPost (parse i e) (root i e))

theorem searchProgramOutput_check (i : I) (e : ℕ) (lo : 1 ≤ e) (hi : e ≤ D) :
    programPostCheck (root i e) (parse i e)
      (Encodable.encode (searchProgramOutput root parse D halt i e)) = true :=
  (programPostCheck_exact _ _ _).mpr (searchProgramOutput_spec root parse D halt i e lo hi).1

theorem searchProgramOutput_decode (i : I) (e : ℕ) (lo : 1 ≤ e) (hi : e ≤ D) :
    (programPostDecode (root i e) (parse i e)
      (Encodable.encode (searchProgramOutput root parse D halt i e))
      (searchProgramOutput_check root parse D halt i e lo hi)).val =
        searchProgramOutput root parse D halt i e := by
  apply Option.some.inj
  exact (programPostDecode (root i e) (parse i e) _
    (searchProgramOutput_check root parse D halt i e lo hi)).property.1.symm.trans
      (Encodable.encodek _)

#print axioms searchProgramOutput_decode
end Q473Plus.Effect.FiniteProof
