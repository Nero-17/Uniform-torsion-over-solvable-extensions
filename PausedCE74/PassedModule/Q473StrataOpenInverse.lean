import Q473StrataOpenUnit
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {K B T : Type} [Field K]

theorem chartOpenInverseAux24 (E : List (MvPolynomial (B ⊕ T) K))
    (q g : MvPolynomial (B ⊕ T) K) {L : Type} [CommRing L] [Algebra K L]
    (f : (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) →ₐ[K] L)
    (u : L) (hu : f (Ideal.Quotient.mk (chartIdeal E g) (rename some q)) * u = 1) :
    ∃ h : (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E (q*g)) →ₐ[K] L,
      (∀ a : MvPolynomial (B ⊕ T) K,
        h (Ideal.Quotient.mk (chartIdeal E (q*g)) (rename some a)) =
        f (Ideal.Quotient.mk (chartIdeal E g) (rename some a))) ∧
      h (Ideal.Quotient.mk (chartIdeal E (q*g)) (X none)) =
        f (Ideal.Quotient.mk (chartIdeal E g) (X none)) * u := by
  let F := f.comp (Ideal.Quotient.mkₐ K (chartIdeal E g))
  let H : MvPolynomial (Option (B ⊕ T)) K →ₐ[K] L :=
    aeval (fun i => Option.elim i (F (X none) * u) (fun j => F (X (some j))))
  have hn : H (X none) = F (X none) * u := by simp [H, Option.elim]
  have hr (a : MvPolynomial (B ⊕ T) K) : H (rename some a) = F (rename some a) := by
    have eq : H.comp (rename (some : B ⊕ T → Option (B ⊕ T))) =
        F.comp (rename (some : B ⊕ T → Option (B ⊕ T))) := by
      ext i
      simp [H, Option.elim]
    exact DFunLike.congr_fun eq a
  have kill (a) (ha : a ∈ chartIdeal E g) : F a = 0 := by
    change f (Ideal.Quotient.mk (chartIdeal E g) a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have sub : chartIdeal E (q*g) ≤ RingHom.ker H.toRingHom := by
    apply Ideal.span_le.mpr
    intro a ha
    change H a = 0
    rcases ha with rfl | ⟨v,hv,rfl⟩
    · have hz := kill (X none * rename some g - 1) (Ideal.subset_span (Or.inl rfl))
      rw [map_sub, map_mul, map_one] at hz
      change F (rename some q) * u = 1 at hu
      rw [map_sub, map_mul, hn, hr, map_one, map_mul (rename some), map_mul F]
      calc
        _ = F (X none) * F (rename some g) * (F (rename some q) * u) - 1 := by ring
        _ = 0 := by rw [hu, mul_one, hz]
    · rw [hr]
      exact kill _ (Ideal.subset_span (Or.inr ⟨v,hv,rfl⟩))
  exact ⟨Ideal.Quotient.liftₐ _ H (fun _ ha => sub ha), hr, hn⟩

#print axioms chartOpenInverseAux24
end Q473Plus.Effect.FiniteProof.Strat23Support
