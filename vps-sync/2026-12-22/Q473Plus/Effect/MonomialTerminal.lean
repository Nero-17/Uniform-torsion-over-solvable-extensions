import Q473Plus.Effect.VerifiedCount
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open Module
variable {K : Type} [Field K] {P : Ranked K → Prop}

theorem monomial_finite (a : Subtype P) (d : ℕ)
    (charts : ∀ b, a.val.family.valid b →
      ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R)
        (S : Finset R), Submodule.span K (S : Set R) = ⊤ ∧ S.card ≤ d ∧
          Nonempty (a.val.family.points b ↪ (R →ₐ[K] K))) :
    ∀ b, a.val.family.valid b → Finite (a.val.family.points b) ∧ Nat.card (a.val.family.points b) ≤ d := by
  intro b hb
  obtain ⟨R, _, _, S, span, bd, ⟨ev⟩⟩ := charts b hb
  let : Module.Finite K R := Module.Finite.of_fg_top ⟨S, span⟩
  have hr := finrank_span_le_ncard (R := K) (S : Set R) S.finite_toSet
  rw [span, finrank_top, Set.ncard_coe_finset] at hr
  exact ⟨Finite.of_injective ev ev.injective,
    (Nat.card_le_card_of_injective ev ev.injective).trans
      ((card_algHom_le_finrank K R K).trans (hr.trans bd))⟩

theorem monomial_terminal (a : Subtype P) (d : ℕ)
    (charts : ∀ b, a.val.family.valid b →
      ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R)
        (S : Finset R), Submodule.span K (S : Set R) = ⊤ ∧ S.card ≤ d ∧
          Nonempty (a.val.family.points b ↪ (R →ₐ[K] K))) :
    geometricStep P a (.terminal d) := by
  exact Or.inr (Or.inr (monomial_finite a d charts))

theorem quotient_monomial_terminal (a : Subtype P) (d : ℕ)
    (charts : ∀ b, a.val.family.valid b →
      ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K))
        (S : Finset (MvPolynomial (Fin n) K ⧸ I))
        (x : a.val.family.points b ↪ (Fin n → K)),
        Submodule.span K (S : Set (MvPolynomial (Fin n) K ⧸ I)) = ⊤ ∧ S.card ≤ d ∧
        ∀ y, ∀ f ∈ I, MvPolynomial.aeval (x y) f = 0) :
    geometricStep P a (.terminal d) := by
  apply monomial_terminal
  intro b hb
  obtain ⟨n,I,S,x,span,bd,vanish⟩ := charts b hb
  let ev := fun y => Ideal.Quotient.liftₐ I (MvPolynomial.aeval (x y)) (vanish y)
  refine ⟨_,inferInstance,inferInstance,S,span,bd,⟨⟨ev,?_⟩⟩⟩
  intro y z h
  apply x.injective
  funext i
  have hh := DFunLike.congr_fun h (Ideal.Quotient.mk I (MvPolynomial.X i))
  simpa [ev] using hh
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
