import Q473Plus.Effect.SectionScans

namespace Q473Plus.Effect.Payload

variable {I : Type} {l : ℕ} (d : Fin l ≃ I) (r : I → ℕ)

def patchEquiv : (Σ q : Fin l, Fin (r (d q))) ≃ (Σ i : I, Fin (r i)) where
  toFun j := ⟨d j.1, j.2⟩
  invFun j := ⟨d.symm j.1, cast (congrArg (fun i => Fin (r i)) (d.apply_symm_apply j.1).symm) j.2⟩
  left_inv j := by
    apply Sigma.ext (d.symm_apply_apply j.1)
    exact cast_heq _ _
  right_inv j := by
    apply Sigma.ext (d.apply_symm_apply j.1)
    exact cast_heq _ _

theorem patchEquiv_symm_fst (j : Σ i, Fin (r i)) :
    ((patchEquiv d r).symm j).1 = d.symm j.1 := rfl

theorem patchEquiv_inv (j : Σ i, Fin (r i)) :
    d ((patchEquiv d r).symm j).1 = j.1 := d.apply_symm_apply j.1

theorem patchBack_inv (j : Σ i, Fin (r i)) :
    (⟨d ((patchEquiv d r).symm j).1, ((patchEquiv d r).symm j).2⟩ : Σ i, Fin (r i)) = j :=
  (patchEquiv d r).apply_symm_apply j

def patchEncodable : Encodable (Σ i : I, Fin (r i)) :=
  Encodable.ofEquiv (Σ q : Fin l, Fin (r (d q))) (patchEquiv d r).symm

def firstPatch (h : Nonempty (Σ i : I, Fin (r i))) : Σ i : I, Fin (r i) := by
  letI := patchEncodable d r
  let decode := Encodable.decode (α := Σ i : I, Fin (r i))
  have hit : ∃ k : ℕ, (decode k).isSome = true := by
    obtain ⟨j⟩ := h
    exact ⟨Encodable.encode j, by simp [decode]⟩
  exact (decode (Nat.find hit)).get (Nat.find_spec hit)

end Q473Plus.Effect.Payload

