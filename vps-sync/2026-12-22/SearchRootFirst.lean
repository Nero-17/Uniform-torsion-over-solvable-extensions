import SearchProgramHalt
namespace Q473Plus.Effect.FiniteProof
open Machine

theorem certificateFirst {β : Type} (decode : ℕ → β) (onto : Function.Surjective decode)
    (check : β → Bool) (witness : ∃ a, check a = true) :
    ∃ n, (certificate decode onto check witness).val = decode n ∧
      check (decode n) = true ∧ ∀ k < n, check (decode k) ≠ true := by
  have hex : ∃ n, check (decode n) = true := by
    obtain ⟨a,ha⟩ := witness
    obtain ⟨n,rfl⟩ := onto a
    exact ⟨n,ha⟩
  let hit := scan (fun i => check (decode i)) hex 0 (Nat.zero_le _)
  refine ⟨hit.val,rfl,hit.property.1,?_⟩
  intro k hk hk'
  rw [hit.property.2] at hk
  exact (Nat.not_le.mpr hk) (Nat.find_min' hex hk')

theorem postBatchFirst {α : Type} [DecidableEq α]
    (parse : ℕ → Option (α × List (Strata α))) (l : List α)
    (h : ∀ x ∈ l, CanPost parse x) (s : List (α × ℕ)) :
    let decode := fun i => (Encodable.decode (α := List ℕ) i).getD []
    ∃ n, (postBatchTicket parse l h s).val = decode n ∧
      (∀ x ∈ l, x ∈ (post parse (decode n) s).map Prod.fst) ∧
      ∀ k < n, ¬ (∀ x ∈ l, x ∈ (post parse (decode k) s).map Prod.fst) := by
  let decode := fun i => (Encodable.decode (α := List ℕ) i).getD []
  have onto : Function.Surjective decode := by
    intro t
    refine ⟨Encodable.encode t,?_⟩
    unfold decode
    rw [Encodable.encodek]
    rfl
  let check := fun t => decide (∀ x ∈ l, x ∈ (post parse t s).map Prod.fst)
  have witness : ∃ t, check t = true := by
    obtain ⟨t,ht⟩ := post_batch_uniform parse l h
    exact ⟨t,decide_eq_true (fun _ hx => ht s hx)⟩
  obtain ⟨n,eq,ok,least⟩ := certificateFirst decode onto check witness
  exact ⟨n,eq,of_decide_eq_true ok,fun k hk p => least k hk (decide_eq_true p)⟩

#print axioms postBatchFirst
end Q473Plus.Effect.FiniteProof
