import Q473Plus.Effect.AwayEquiv
namespace Q473Plus.Effect.RelativeConstants
theorem compose_chart_away {k P S T B : Type} [Field k] [CommRing P] [CommRing S] [CommRing T]
    [CommRing B] [Algebra k B] [Algebra k P] [Algebra k S] [Algebra k T] [Algebra P S]
    [Algebra P T] [IsScalarTower k P S] [IsScalarTower k P T] (a : P)
    (e : B ≃ₐ[k] T)
    (j : Localization.Away (algebraMap P T a) ≃ₐ[P] Localization.Away (algebraMap P S a)) :
    ∃ b : B, Nonempty (Localization.Away b ≃ₐ[k] Localization.Away (algebraMap P S a)) := by
  obtain ⟨b,hb⟩ := e.surjective (algebraMap P T a)
  have h := away_equiv e b
  rw [hb] at h
  exact ⟨b,⟨h.some.trans (j.restrictScalars k)⟩⟩

theorem normalized_chart_away (k ι : Type) [Field k] {S : Type} [CommRing S] [IsDomain S]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    (s : S) (a : MvPolynomial ι k) (F : MvPolynomial (Option ι) k)
    (e : Nonempty ((MvPolynomial (Option ι) k ⧸ Ideal.span {F}) ≃ₐ[k]
        Algebra.adjoin (MvPolynomial ι k) {s}))
    (j : Nonempty (Localization.Away (algebraMap (MvPolynomial ι k)
        (Algebra.adjoin (MvPolynomial ι k) {s}) a) ≃ₐ[MvPolynomial ι k]
        Localization.Away (algebraMap (MvPolynomial ι k) S a))) :
    ∃ b : MvPolynomial (Option ι) k ⧸ Ideal.span {F},
      Nonempty (Localization.Away b ≃ₐ[k] Localization.Away (algebraMap (MvPolynomial ι k) S a)) :=
  compose_chart_away a e.some j.some
#print axioms normalized_chart_away
end Q473Plus.Effect.RelativeConstants
