import AtlasCoeffEncode

namespace Q473Plus.Effect.Atlas.Query

theorem encodeJacShared (K : Type) [Field K] [Algebra K ℂ] {b : ℕ}
    (E : Fin b → List (Formula ℂ (Fin b)))
    (G : Fin b → Fin b → Formula ℂ (Fin b))
    (B : ∀ j, Fin (E j).length → Fin (E j).length → Fin (E j).length → Formula ℂ (Fin b))
    (C : ∀ j, Fin b → Fin (E j).length → Formula ℂ (Fin b)) :
    ∃ c : ℕ, ∃ z : Fin c → ℂ, ∃ e : Formula ℂ (Fin b) → Formula K (Fin b ⊕ Fin c),
      (∀ j u, specializeGraphParameter z (e ((E j).get u)) = (E j).get u) ∧
      (∀ j i, specializeGraphParameter z (e (G j i)) = G j i) ∧
      (∀ j i u v, specializeGraphParameter z (e (B j i u v)) = B j i u v) ∧
      (∀ j i u, specializeGraphParameter z (e (C j i u)) = C j i u) := by
  classical
  let I := Σ j : Fin b, Fin (E j).length ⊕ Fin b ⊕
    (Fin (E j).length × Fin (E j).length × Fin (E j).length) ⊕
    (Fin b × Fin (E j).length)
  let p : I → Formula ℂ (Fin b) := fun a =>
    Sum.elim (E a.1).get (Sum.elim (G a.1) (Sum.elim
      (fun t => B a.1 t.1 t.2.1 t.2.2) (fun t => C a.1 t.1 t.2))) a.2
  obtain ⟨c, z, f, hf⟩ := encodeComplexFamily K (fun _ : I => b) p
  let e : Formula ℂ (Fin b) → Formula K (Fin b ⊕ Fin c) := fun q =>
    if h : ∃ a : I, p a = q then f h.choose else .coeff 0
  have he (a : I) : specializeGraphParameter z (e (p a)) = p a := by
    have h : ∃ i : I, p i = p a := ⟨a, rfl⟩
    unfold e
    rw [dif_pos h, hf, h.choose_spec]
  exact ⟨c, z, e, fun j u => he ⟨j, .inl u⟩,
    fun j i => he ⟨j, .inr (.inl i)⟩,
    fun j i u v => he ⟨j, .inr (.inr (.inl (i, u, v)))⟩,
    fun j i u => he ⟨j, .inr (.inr (.inr (i, u)))⟩⟩

#print axioms encodeJacShared
end Q473Plus.Effect.Atlas.Query
