import AtlasStrat23GenericMap
import AtlasStrat23KerLift

namespace Q473Plus.Effect.FiniteProof.Strat22
open MvPolynomial
variable {A S : Type} [CommRing A] [CommRing S]

theorem support_open (u : A →+* S) [IsDomain (A ⧸ RingHom.ker u)]
    (ft : RingHom.FiniteType u) (dim : genericZero (RingHom.kerLift u)) :
    ∃ a : A, u a ≠ 0 ∧ ∀ (Ω σ : Type) [Field Ω] (y : A →+* Ω)
      (I : Ideal (MvPolynomial σ Ω))
      (φ : S →+* (MvPolynomial σ Ω ⧸ I)),
      (∀ b, φ (u b) = algebraMap Ω (MvPolynomial σ Ω ⧸ I) (y b)) →
      (∀ i : σ, ∃ b, φ b = Ideal.Quotient.mk I (X i)) →
      y a ≠ 0 → Ring.KrullDimLE 0 (MvPolynomial σ Ω ⧸ I) := by
  obtain ⟨s,hs,bd⟩ := genericZero_open _ (supportFiniteType u ft).1 dim
  obtain ⟨a,ha,ua⟩ := supportRepresentative u s hs
  refine ⟨a,ua,?_⟩
  intro Ω σ _ y I φ compat vars ne
  cases subsingleton_or_nontrivial (MvPolynomial σ Ω ⧸ I) with
  | inl h =>
    haveI := h
    infer_instance
  | inr h =>
    haveI := h
    have ker : ∀ b ∈ RingHom.ker u, y b = 0 := by
      intro b hb
      apply (algebraMap Ω (MvPolynomial σ Ω ⧸ I)).injective
      rw [← compat,show u b = 0 from hb,map_zero,map_zero]
    let v := Ideal.Quotient.lift (RingHom.ker u) y ker
    have nv : v s ≠ 0 := by rw [← ha]; exact ne
    refine bd Ω σ v I nv (ontoFibre_of_vars _ _ _ φ ?_ vars)
    intro t
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective t
    exact compat b

#print axioms support_open
end Q473Plus.Effect.FiniteProof.Strat22
