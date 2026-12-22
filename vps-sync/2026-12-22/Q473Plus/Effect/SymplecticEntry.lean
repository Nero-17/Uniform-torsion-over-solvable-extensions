import Q473Plus.Effect.MarkedBasis
namespace Q473Plus.Effect.Atlas.Query
variable {H : Type} [AddCommGroup H] {N m : ℕ} [NeZero N]

def symplecticEntry (N : ℕ) (i j : Fin (m+m)) : ZMod N :=
  Sum.elim
    (fun a => Sum.elim (fun _ => 0) (fun b => if a = b then 1 else 0) (finSumFinEquiv.symm j))
    (fun a => Sum.elim (fun b => if a = b then -1 else 0) (fun _ => 0) (finSumFinEquiv.symm j))
    (finSumFinEquiv.symm i)

theorem symplectic_basis (b : Fin (m+m) → torsionPoints N H)
    (w : torsionPoints N H →+ torsionPoints N H →+ ZMod N)
    (pair : ∀ i j, w (b i) (b j) = symplecticEntry N i j)
    (card : Nat.card (torsionPoints N H) = N ^ (m+m)) :
    ∃ e : (Fin (m+m) → ZMod N) ≃+ torsionPoints N H, ∀ i, e (Pi.single i 1) = b i := by
  apply marked_basis b w _ card
  let s : Fin m ⊕ Fin m ≃ Fin (m+m) := finSumFinEquiv
  intro i
  obtain ⟨i,rfl⟩ := s.surjective i
  rcases i with i|i
  · refine ⟨b (s (.inr i)),?_⟩
    intro j
    obtain ⟨j,rfl⟩ := s.surjective j
    cases j <;> simp only [map_neg,pair,symplecticEntry,s,Equiv.symm_apply_apply,
      Sum.elim_inl,Sum.elim_inr,Equiv.apply_eq_iff_eq] <;> simp
  · refine ⟨-b (s (.inl i)),?_⟩
    intro j
    obtain ⟨j,rfl⟩ := s.surjective j
    cases j <;> simp only [map_neg,pair,symplecticEntry,s,Equiv.symm_apply_apply,
      Sum.elim_inl,Sum.elim_inr,Equiv.apply_eq_iff_eq] <;> simp
    split <;> simp_all
end Q473Plus.Effect.Atlas.Query
