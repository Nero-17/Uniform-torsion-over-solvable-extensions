import Q473Plus.Effect.ConeDegree

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial

def pureCone {r : ℕ} {Ω : Type} [Field Ω]
    (I : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) (a : ℕ) : Prop :=
  ∀ P ∈ I.minimalPrimes, ringKrullDim (MvPolynomial (Fin 1 × Fin r) Ω ⧸ P) = a

private theorem pure_comap_minimal {A : Type} [CommRing A]
    (F G : A →+* A) (left : ∀ x, G (F x) = x) (right : ∀ x, F (G x) = x)
    (I P : Ideal A) (hp : P ∈ (Ideal.map F I).minimalPrimes) :
    P.comap F ∈ I.minimalPrimes := by
  refine ⟨⟨hp.1.1.comap F, Ideal.map_le_iff_le_comap.mp hp.1.2⟩, ?_⟩
  intro J hj hle
  have incl : Ideal.map F I ≤ J.comap G := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change G (F x) ∈ J
    rw [left]
    exact hj.2 hx
  have back : J.comap G ≤ P := by
    intro y hy
    have he : F (G y) ∈ P := hle (show G y ∈ J from hy)
    rwa [right] at he
  have hm : P ≤ J.comap G := hp.2 ⟨hj.1.comap G, incl⟩ back
  intro x hx
  have he : G (F x) ∈ J := hm (show F x ∈ P from hx)
  rwa [left] at he

private theorem pure_quotient_dim {A : Type} [CommRing A] (F : A →+* A)
    (surj : Function.Surjective F) (P : Ideal A) :
    ringKrullDim (A ⧸ P.comap F) = ringKrullDim (A ⧸ P) := by
  let φ : A ⧸ P.comap F →+* A ⧸ P :=
    Ideal.Quotient.lift (P.comap F) ((Ideal.Quotient.mk P).comp F)
      (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  have bij : Function.Bijective φ := by
    constructor
    · intro x y h
      obtain ⟨a, rfl⟩ := (show Function.Surjective (Ideal.Quotient.mk (P.comap F)) from
        Ideal.Quotient.mk_surjective) x
      obtain ⟨b, rfl⟩ := (show Function.Surjective (Ideal.Quotient.mk (P.comap F)) from
        Ideal.Quotient.mk_surjective) y
      change Ideal.Quotient.mk P (F a) = Ideal.Quotient.mk P (F b) at h
      apply sub_eq_zero.mp
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      change F (a - b) ∈ P
      rw [map_sub, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, h, sub_self]
    · intro y
      obtain ⟨a,rfl⟩ := (show Function.Surjective (Ideal.Quotient.mk P) from
        Ideal.Quotient.mk_surjective) y
      obtain ⟨b,rfl⟩ := surj a
      exact ⟨Ideal.Quotient.mk (P.comap F) b,rfl⟩
  exact ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective φ bij)

theorem pureCone_move {r : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (I : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) {a : ℕ} (h : pureCone I a) :
    pureCone (Ideal.map (framePull 1 f).toRingHom I) a := by
  intro P hp
  have hm := pure_comap_minimal (framePull 1 f).toRingHom (framePull 1 f.symm).toRingHom
    (framePull_inverse f) (framePull_inverse f.symm) I P hp
  exact (pure_quotient_dim (framePull 1 f).toRingHom
    (fun x => ⟨framePull 1 f.symm x,framePull_inverse f.symm x⟩) P).symm.trans (h _ hm)

end Q473Plus.Effect.Atlas.Query

