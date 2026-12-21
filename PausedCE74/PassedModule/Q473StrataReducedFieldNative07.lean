import Q473StrataOpenFibre86
namespace Q473Plus.Effect.FiniteProof.Strat23Support
theorem reducedFieldLiftNative07 {A K : Type} [CommRing A] [Field K]
    (f : A →+* K) :
    ∃! g : (A ⧸ nilradical A) →+* K,
      ∀ a : A, g (Ideal.Quotient.mk (nilradical A) a) = f a := by
  have h : ∀ a ∈ nilradical A, f a = 0 := by
    intro a ha
    have hn : IsNilpotent a := mem_nilradical.mp ha
    exact (hn.map f).eq_zero
  refine ⟨Ideal.Quotient.lift (nilradical A) f h, ?_, ?_⟩
  · intro a
    rfl
  · intro g hg
    apply RingHom.ext
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hg a

theorem reducedFieldSampleNative07 {A K : Type} [CommRing A] [Field K]
    {j : ℕ} (e : Fin j ↪ (A →+* K)) :
    ∃ v : Fin j ↪ ((A ⧸ nilradical A) →+* K),
      ∀ i a, v i (Ideal.Quotient.mk (nilradical A) a) = e i a := by
  choose v hv using fun i => (reducedFieldLiftNative07 (e i)).exists
  have inj : Function.Injective v := by
    intro i k hik
    apply e.injective
    apply RingHom.ext
    intro a
    rw [← hv i a, ← hv k a, hik]
  exact ⟨⟨v,inj⟩,hv⟩
end Q473Plus.Effect.FiniteProof.Strat23Support
