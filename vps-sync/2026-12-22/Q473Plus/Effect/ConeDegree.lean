import Q473Plus.Effect.ConeTransform
import Q473Plus.Effect.FrameHilbert

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {Ω : Type} [Field Ω] {r t : ℕ}

theorem framePull_degree (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (P : MvPolynomial (Fin t × Fin r) Ω) {n : ℕ} (hp : P.IsHomogeneous n) :
    (framePull t f P).IsHomogeneous n := by
  classical
  have hx (i : Fin t × Fin r) : (framePull t f (X i)).IsHomogeneous 1 := by
    rw [framePull,aeval_X]
    apply IsHomogeneous.sum
    intro j _
    apply IsHomogeneous.C_mul
    exact isHomogeneous_X Ω (i.1,j)
  rw [P.as_sum,map_sum]
  apply IsHomogeneous.sum
  intro d hd
  rw [monomial_eq,map_mul,framePull,aeval_C]
  apply IsHomogeneous.C_mul
  rw [Finsupp.prod,map_prod]
  simp only [map_pow]
  have deg : ∑ i ∈ d.support, d i = n := by
    have he := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using he
  rw [← deg]
  apply IsHomogeneous.prod _ _ (fun i => d i)
  intro i _
  simpa [framePull] using (hx i).pow (d i)

theorem framePull_inverse [IsAlgClosed Ω] (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (P : MvPolynomial (Fin t × Fin r) Ω) :
    framePull t f.symm (framePull t f P) = P := by
  apply MvPolynomial.funext
  intro z
  rw [← aeval_eq_eval,framePull_eval,framePull_eval]
  have h : Function.uncurry (inFrame f (Function.uncurry (inFrame f.symm z))) = z := by
    funext i
    simp [Function.uncurry,inFrame]
  rw [h]

theorem framePull_hilbert [IsAlgClosed Ω] (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (I : Ideal (MvPolynomial (Fin t × Fin r) Ω)) (n : ℕ) :
    Module.finrank Ω ↥(I.restrictScalars Ω ⊓ homogeneousSubmodule (Fin t × Fin r) Ω n) =
      Module.finrank Ω ↥((Ideal.map (framePull t f).toRingHom I).restrictScalars Ω ⊓
        homogeneousSubmodule (Fin t × Fin r) Ω n) := by
  let e : MvPolynomial (Fin t × Fin r) Ω ≃ₗ[Ω] MvPolynomial (Fin t × Fin r) Ω :=
    { (framePull t f).toLinearMap with
      invFun := framePull t f.symm
      left_inv := framePull_inverse f
      right_inv := framePull_inverse f.symm }
  refine degreePiece_finrank_transport e _ _ (homogeneousSubmodule _ Ω) ?_ ?_ n
  · intro P
    change (framePull t f).toRingHom P ∈ Ideal.map (framePull t f).toRingHom I ↔ P ∈ I
    rw [Ideal.mem_map_iff_of_surjective _ (show Function.Surjective (framePull t f).toRingHom
      from e.surjective)]
    constructor
    · rintro ⟨Q,hQ,h⟩
      exact (show Q = P from e.injective h) ▸ hQ
    · exact fun h => ⟨P,h,rfl⟩
  · intro d P
    change (framePull t f P).IsHomogeneous d ↔ P.IsHomogeneous d
    refine ⟨fun h => ?_,framePull_degree f P⟩
    simpa only [framePull_inverse] using framePull_degree f.symm _ h
end Q473Plus.Effect.Atlas.Query



