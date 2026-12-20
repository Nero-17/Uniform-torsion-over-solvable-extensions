import AtlasStrat23Model

namespace Q473Plus.Effect.FiniteProof.Strat22

variable {A S Ω T : Type*} [CommRing A] [CommRing S] [Field Ω] [CommRing T]
    (u : A →+* S) (y : A →+* Ω) (x : S →+* Ω) (hx : x.comp u = y)

noncomputable def chartSupportMap : (A ⧸ RingHom.ker u) →+* S :=
  Ideal.Quotient.lift (RingHom.ker u) u (fun _ h => h)

include hx in
theorem chartSupportFactor :
    ∃ v : (A ⧸ RingHom.ker u) →+* Ω,
      v.comp (Ideal.Quotient.mk (RingHom.ker u)) = y ∧
      ∀ {T : Type*} [CommRing T] (i : Ω →+* T) (φ : S →+* T),
        φ.comp u = i.comp y → φ.comp (chartSupportMap u) = i.comp v := by
  refine ⟨x.comp (chartSupportMap u), ?_, ?_⟩
  · apply RingHom.ext
    intro a
    exact DFunLike.congr_fun hx a
  · intro T _ i φ h
    apply RingHom.ext
    intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    change φ (u b) = i (x (u b))
    exact (DFunLike.congr_fun h b).trans (congrArg i (DFunLike.congr_fun hx b).symm)

#print axioms chartSupportFactor
end Q473Plus.Effect.FiniteProof.Strat22
