import Q473Plus.Effect.GeometricFamily
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (F : GeometricFamily K)

theorem sample_piece {b : Spec (CommRingCat.of K) ⟶ F.B}
    (B : Set ↥F.B) (T : Set ↥F.X) {k : ℕ} (e : Fin k ↪ F.points b) (s : Finset (Fin k))
    (inside : ∀ i ∈ s, ({F with base := B, total := T} : GeometricFamily K).valid b ∧
      (e i).val (IsLocalRing.closedPoint K) ∈ T) :
    s.card = 0 ∨ ({F with base := B, total := T} : GeometricFamily K).occurs s.card := by
  by_cases empty : s.card = 0
  · exact .inl empty
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
  refine Or.inr (sample {F with base := B, total := T} (inside i hi).1 s
    (fun j => ⟨(e j.val).val,(e j.val).property.1,(inside j.val j.property).2⟩) ?_)
  intro x y h
  have eq := congrArg Subtype.val h
  exact Subtype.ext (e.injective (Subtype.ext eq))

theorem occurs_split (B₁ B₂ : Set ↥F.B) (T₁ T₂ : Set ↥F.X)
    (cover : ∀ b, F.valid b → ∀ x : F.points b,
      (({F with base := B₁, total := T₁} : GeometricFamily K).valid b ∧
        x.val (IsLocalRing.closedPoint K) ∈ T₁) ∨
      (({F with base := B₂, total := T₂} : GeometricFamily K).valid b ∧
        x.val (IsLocalRing.closedPoint K) ∈ T₂))
    (k : ℕ) (occ : F.occurs k) :
    ∃ i j, (i = 0 ∨ ({F with base := B₁, total := T₁} : GeometricFamily K).occurs i) ∧
      (j = 0 ∨ ({F with base := B₂, total := T₂} : GeometricFamily K).occurs j) ∧ k ≤ i + j := by
  classical
  obtain ⟨b,hb,⟨e⟩⟩ := occ
  let P := fun i : Fin k => ({F with base := B₁, total := T₁} : GeometricFamily K).valid b ∧
    (e i).val (IsLocalRing.closedPoint K) ∈ T₁
  refine ⟨_,_,F.sample_piece B₁ T₁ e (Finset.univ.filter P)
    (fun _ h => (Finset.mem_filter.mp h).2),
    F.sample_piece B₂ T₂ e (Finset.univ.filter (fun i => ¬ P i))
      (fun i h => (cover b hb (e i)).resolve_left (Finset.mem_filter.mp h).2),?_⟩
  rw [Finset.card_filter_add_card_filter_not]
  simp
end Q473Plus.Effect.Payload.GeometricFamily
