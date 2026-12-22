import Q473Plus.Effect.ChartNormal

namespace Q473Plus.Effect.Atlas.Query
open Module

theorem normal_finrank {K : Type} [Field K] {a q : ℕ}
    (code : (Fin q → Fin a) → ℕ) (D : Submodule K (Fin a → K))
    (v : Fin a → Fin a → K) (h : chartNormal code D v) :
    Module.finrank K ((Fin a → K) ⧸ D) = q := by
  obtain ⟨pick,coords,hi,_,ha,_⟩ := h
  let W := Submodule.span K (Set.range fun j => D.mkQ (Pi.single (pick j) 1))
  have single (i : Fin a) : D.mkQ (Pi.single i 1) ∈ W := by
    rw [← ha i]
    exact Submodule.sum_mem W fun j _ =>
      Submodule.smul_mem W _ (Submodule.subset_span ⟨j,rfl⟩)
  have hs : ⊤ ≤ W := by
    intro y _
    obtain ⟨x,rfl⟩ := D.mkQ_surjective y
    have expand : (∑ i, x i • (Pi.single i 1 : Fin a → K)) = x := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← expand, map_sum]
    simp only [map_smul]
    exact Submodule.sum_mem W fun i _ => Submodule.smul_mem W _ (single i)
  let b := Basis.mk hi hs
  exact (finrank_eq_card_basis b).trans (Fintype.card_fin q)

end Q473Plus.Effect.Atlas.Query

