import Q473Plus.Effect.CutPoint

namespace Q473Plus.Effect.Degree
variable {K J : Type} [Field K] (E : Set (MvPolynomial J K)) (d : ℕ)

theorem coefficient_sample (m : ℕ) (h : (coefficientFamily E d).occurs m)
    (coord : ∀ b, (coefficientFamily E d).valid b → ∃ a : Fin d → K,
      Nonempty ((coefficientFamily E d).points b ↪ coefficientFibre E d a)) :
    ∃ (a : Fin d → K) (s : Finset (J × Fin d → K)), m = s.card ∧ ∀ x ∈ s,
      MvPolynomial.aeval (Sum.elim a x) (separableOpen K J d) ≠ 0 ∧
      ∀ F ∈ E, ∀ i : Fin d,
        MvPolynomial.aeval (Sum.elim a x) ((universalResidue d F).coeff i.val) = 0 := by
  obtain ⟨b,hb,⟨sample⟩⟩ := h
  obtain ⟨a,⟨embed⟩⟩ := coord b hb
  let points : Fin m ↪ (J × Fin d → K) :=
    ⟨fun i => (embed (sample i)).val,
      fun _ _ e => sample.injective (embed.injective (Subtype.ext e))⟩
  refine ⟨a,Finset.univ.map points,by simp,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  exact (embed (sample i)).property

#print axioms coefficient_sample
end Q473Plus.Effect.Degree
