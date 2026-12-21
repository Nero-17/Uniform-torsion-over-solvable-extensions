import Mathlib

namespace Q473Plus.Effect.Payload.HilbertSingle

theorem realize_disjoint {R : Type} [CommRing R] (I : Ideal R) (S : Submonoid R)
    (h : Disjoint (I : Set R) (S : Set R)) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (f : R →+* K),
      (∀ x ∈ I, f x = 0) ∧ (∀ x ∈ S, f x ≠ 0) := by
  obtain ⟨P, hP, hIP, hd⟩ := Ideal.exists_le_prime_disjoint I S h
  letI : P.IsPrime := hP
  let F := FractionRing (R ⧸ P)
  let K := AlgebraicClosure F
  let g := (algebraMap F K).comp (algebraMap (R ⧸ P) F)
  have hg : Function.Injective g :=
    (algebraMap F K).injective.comp (IsFractionRing.injective (R ⧸ P) F)
  refine ⟨K, inferInstance, inferInstance, g.comp (Ideal.Quotient.mk P), ?_, ?_⟩
  · intro x hx
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (hIP hx), map_zero]
  · intro x hx he
    have hxP : x ∈ P :=
      Ideal.Quotient.eq_zero_iff_mem.mp (hg (he.trans (map_zero g).symm))
    exact Set.disjoint_left.mp hd hxP hx

end Q473Plus.Effect.Payload.HilbertSingle
