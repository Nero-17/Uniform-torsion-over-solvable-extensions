import Q473StrataReducedFieldNative07
namespace Q473Plus.Effect.FiniteProof.Strat23Support
theorem reducedOverBaseNative09 {B A K : Type} [CommRing B] [CommRing A] [Field K]
    (i : B →+* A) (s : B →+* K) (f : A →+* K) (h : f.comp i = s) :
    ∃! g : (A ⧸ nilradical A) →+* K,
      (∀ a, g (Ideal.Quotient.mk (nilradical A) a) = f a) ∧
      g.comp ((Ideal.Quotient.mk (nilradical A)).comp i) = s := by
  obtain ⟨g,hg,hu⟩ := reducedFieldLiftNative07 f
  refine ⟨g,⟨hg,?_⟩,fun k hk => hu k hk.1⟩
  rw [← h]
  apply RingHom.ext
  intro b
  exact hg (i b)

theorem reducedPrincipalCoverNative09 {B A K ι : Type} [CommRing B] [CommRing A] [Field K]
    (i : B →+* A) (s : B →+* K) (u : ι → A) :
    (∀ f : A →+* K, f.comp i = s → ∃ j, f (u j) ≠ 0) ↔
    (∀ g : (A ⧸ nilradical A) →+* K,
      g.comp ((Ideal.Quotient.mk (nilradical A)).comp i) = s →
      ∃ j, g (Ideal.Quotient.mk (nilradical A) (u j)) ≠ 0) := by
  constructor
  · intro h g hg
    exact h (g.comp (Ideal.Quotient.mk (nilradical A))) hg
  · intro h f hf
    obtain ⟨g,⟨hg,hs⟩,_⟩ := reducedOverBaseNative09 i s f hf
    obtain ⟨j,hj⟩ := h g hs
    exact ⟨j,by rw [← hg (u j)]; exact hj⟩
end Q473Plus.Effect.FiniteProof.Strat23Support
