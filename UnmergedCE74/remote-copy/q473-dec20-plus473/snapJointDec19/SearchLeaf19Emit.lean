import SearchLeaf19Charts

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query

theorem fibre_finset_of_natCard {ι α β : Type} (P : ι → α → β → Prop)
    (b : ι → ℕ)
    (h : ∀ j x, Finite {y // P j x y} ∧ Nat.card {y // P j x y} ≤ b j) :
    ∀ j x, ∃ a : Finset β, a.card ≤ b j ∧ ∀ y, P j x y → y ∈ a := by
  classical
  intro j x
  obtain ⟨hf, hc⟩ := h j x
  letI := hf
  letI := Fintype.ofFinite {y // P j x y}
  refine ⟨Finset.univ.image (fun y : {y // P j x y} => y.val), ?_, ?_⟩
  · exact Finset.card_image_le.trans (by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact hc)
  · intro y hy
    exact Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩

variable {R k Ω α : Type} [Field k] [Field Ω] [Algebra k Ω] {p r s n t : ℕ}

theorem emit_inverse_chart [DecidableEq α] [Encodable α]
    (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (correct : ∀ a, solve a = true ↔ holds c a (Empty.elim : Empty → Ω))
    (q : Query R (Fin t ⊕ Fin p)) (e : (Fin r ⊕ Fin s) ≃ Fin t)
    (f : (Fin p → Ω) → (Fin r → Ω) → Fin s → Ω)
    (P : Fin n → (Fin p → Ω) → (Fin r → Ω) → Prop)
    (finite : ∀ j, ∃ d : ℕ, ∀ x,
      Finite {y // P j x y} ∧ Nat.card {y // P j x y} ≤ d)
    (decode : ∀ (x : Fin p → Ω) (v : Fin t → Ω), holds c q (Sum.elim v x) →
      (∀ j, f x (fun a => v (e (.inl a))) j * v (e (.inr j)) = 1) ∧
      ∃ j, P j x (fun a => v (e (.inl a))))
    (verify : α → Instruction α → ℕ → Bool) (root : α)
    (leaf : ∀ d, verify root (.leaf d) 0 = solve (fibreLeaf one q d)) :
    ∃ m, Derives (readPlans (parseCode verify)) (root,m) := by
  choose b hb using finite
  have hit := inverse_chart_hit c one ho solve correct q e f P b
    (fibre_finset_of_natCard P b hb) decode
  apply emit_code verify root (.leaf (∑ j, b j)) 0 ((leaf _).trans hit)
  simp [plans,Machine.support]

#print axioms emit_inverse_chart
end Q473Plus.Effect.FiniteProof.Leaf19
