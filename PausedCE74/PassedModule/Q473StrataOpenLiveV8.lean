import Q473StrataOpenK
import Q473StrataLiftQ

namespace Q473Plus.Effect.FiniteProof.Strat22
open Topology MvPolynomial

theorem livePolynomialProjection21 {K B T Y X : Type} [Field K]
    [TopologicalSpace Y] [TopologicalSpace X]
    (I : Ideal (MvPolynomial B K)) (J : Ideal (MvPolynomial (Option (B ⊕ T)) K))
    (base : Y → PrimeSpectrum (MvPolynomial B K ⧸ I)) (emb : IsInducing base)
    (chart : X → PrimeSpectrum (MvPolynomial (Option (B ⊕ T)) K ⧸ J))
    (p : X → Y) {U : Set Y} {D : Set X} (hU : IsOpen U) (hD : IsOpen D)
    (hop : IsOpenMap (fun x : ↥(p ⁻¹' U) => (⟨p x.val, x.property⟩ : U)))
    (hne : (D ∩ p ⁻¹' U).Nonempty) (r : ℕ)
    (dim : ∀ b ∈ U, topologicalKrullDim ↥(p ⁻¹' {b}) ≤ r)
    (aboveBase : ∀ x ∈ D, PrimeSpectrum.comap (Ideal.Quotient.mk I) (base (p x)) =
      PrimeSpectrum.comap ((Ideal.Quotient.mk J).comp
        (rename (fun i : B => (some (Sum.inl i) : Option (B ⊕ T)))).toRingHom) (chart x)) :
    ∃ s : MvPolynomial B K, Ideal.Quotient.mk J (rename (fun i : B => some (Sum.inl i)) s) ≠ 0 ∧
      (∃ b ∈ U, Ideal.Quotient.mk I s ∉ (base b).asIdeal) ∧
      ∀ b : Y, Ideal.Quotient.mk I s ∉ (base b).asIdeal →
        b ∈ U ∧ (∃ x ∈ D, p x = b) ∧ topologicalKrullDim ↥(p ⁻¹' {b}) ≤ r := by
  obtain ⟨op, ⟨b, hb⟩, live, _⟩ := Q473.Strata.shrinkOverOpenLive p hU hD hop hne r dim
  obtain ⟨x, hx, e⟩ := (live b hb).1
  subst b
  obtain ⟨s, nz, hs, sub⟩ := principalPolynomialProjection21 I J base emb
    (U ∩ p '' D) op (p x) hb (chart x) (aboveBase x hx)
  exact ⟨s, nz, ⟨p x, hb.1, hs⟩, fun y hy => ⟨(sub hy).1, live y (sub hy)⟩⟩

#print axioms livePolynomialProjection21
end Q473Plus.Effect.FiniteProof.Strat22
