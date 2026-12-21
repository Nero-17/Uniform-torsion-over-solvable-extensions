import Q473HilbertFirstChainDimensions

open TopologicalSpace
namespace Q473Plus.Effect.Payload

theorem hilbert_strict_chain_max473 {X I : Type} [TopologicalSpace X]
    [Fintype I] [Nonempty I] (V : I → Set X)
    (opened : ∀ i, IsOpen (V i)) (cover : ∀ x, ∃ i, x ∈ V i)
    (rank : I → ℕ)
    (localChains : ∀ i n, n ≤ rank i ↔
      ∃ c : Fin (n+1) → V i, ∀ a b, a < b →
        (c a).val ⤳ (c b).val ∧ (c a).val ≠ (c b).val) :
    ∃ i, (∀ j, rank j ≤ rank i) ∧ ∀ n : ℕ, n ≤ rank i ↔
      ∃ c : Fin (n+1) → X, Function.Injective c ∧ ∀ a b, a ≤ b → c a ⤳ c b := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ rank Finset.univ_nonempty
  refine ⟨i, fun j => hi j (Finset.mem_univ _), ?_⟩
  intro n
  constructor
  · intro hn
    obtain ⟨c, hc⟩ := (localChains i n).mp hn
    refine ⟨fun a => (c a).val, ?_, ?_⟩
    · intro a b e
      rcases lt_trichotomy a b with h | h | h
      · exact ((hc a b h).2 e).elim
      · exact h
      · exact ((hc b a h).2 e.symm).elim
    · intro a b h
      rcases h.eq_or_lt with rfl | hlt
      · exact specializes_refl _
      · exact (hc a b hlt).1
  · rintro ⟨c, inj, spec⟩
    obtain ⟨j, hj⟩ := cover (c (Fin.last n))
    have inside (a : Fin (n+1)) : c a ∈ V j :=
      (spec a (Fin.last n) (Fin.le_last a)).mem_open (opened j) hj
    refine le_trans ((localChains j n).mpr ?_) (hi j (Finset.mem_univ _))
    exact ⟨fun a => ⟨c a, inside a⟩, fun a b h =>
      ⟨spec a b h.le, fun e => h.ne (inj e)⟩⟩

end Q473Plus.Effect.Payload
