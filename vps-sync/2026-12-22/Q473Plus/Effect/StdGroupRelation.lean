import Q473Plus.Effect.StdGroupFrame
import Q473Plus.Effect.ChartSegrePull

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Ω : Type} [Field Ω] {r n : ℕ}

def groupRel (idx : Fin n ≃ TripleIndex r) (Q : Ideal (MvPolynomial (Fin 1 × Fin n) Ω))
    (a b d : Fin r → Ω) : Prop :=
  (fun j : Fin 1 × Fin n => segrePoint a b d (idx j.2)) ∈ zeroLocus Ω Q

theorem group_zero_scale (Q : Ideal (MvPolynomial (Fin 1 × Fin n) Ω))
    (hom : Q.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin n) Ω))
    (z : Fin 1 × Fin n → Ω) (s : Ω) (hs : s ≠ 0) :
    s • z ∈ zeroLocus Ω Q ↔ z ∈ zeroLocus Ω Q := by
  have scale (v : Fin 1 × Fin n → Ω) (hv : v ∈ zeroLocus Ω Q) (t : Ω) :
      t • v ∈ zeroLocus Ω Q := by
    apply mem_zeroLocus_iff.mpr
    intro p hp
    change aeval (t • v) p = 0
    rw [← sum_homogeneousComponent p, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have e := mem_zeroLocus_iff.mp hv _ (homogeneousComponent_mem_of_mem hom hp i)
    change aeval v (homogeneousComponent i p) = 0 at e
    rw [aeval_eq_eval] at e
    have hi : (homogeneousComponent i p).IsHomogeneous i := homogeneousComponent_mem i p
    rw [aeval_eq_eval, hi.eval_smul, e]
    simp
  exact ⟨fun h => by simpa only [inv_smul_smul₀ hs] using scale _ h s⁻¹, fun h => scale _ h s⟩

theorem groupRel_move [IsAlgClosed Ω] (idx : Fin n ≃ TripleIndex r)
    (Q : Ideal (MvPolynomial (Fin 1 × Fin n) Ω))
    (hom : Q.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin n) Ω))
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) (a b d : normVectors r Ω) :
    groupRel idx (Ideal.map (framePull 1 (segreChange idx f)).toRingHom Q)
      (normFrame f a).val (normFrame f b).val (normFrame f d).val ↔
      groupRel idx Q a.val b.val d.val := by
  obtain ⟨s,hs,ea⟩ := normFrame_scale f a
  obtain ⟨t,ht,eb⟩ := normFrame_scale f b
  obtain ⟨u,hu,ed⟩ := normFrame_scale f d
  let v := segrePoint a.val b.val d.val ∘ idx
  let w := segrePoint (normFrame f a).val (normFrame f b).val (normFrame f d).val ∘ idx
  have ew : w = (s*t*u) • segreChange idx f v := by
    unfold w v
    rw [ea,eb,ed,segreChange_point]
    funext j
    simp only [Function.comp_apply,segrePoint,Pi.smul_apply,smul_eq_mul]
    ring
  have pull (z : Fin 1 × Fin n → Ω) :
      z ∈ zeroLocus Ω (Ideal.map (framePull 1 (segreChange idx f)).toRingHom Q) ↔
      Function.uncurry (inFrame (segreChange idx f) z) ∈ zeroLocus Ω Q := by
    rw [mem_zeroLocus_iff,mem_zeroLocus_iff]
    change Ideal.map (framePull 1 (segreChange idx f)).toRingHom Q ≤
      RingHom.ker (aeval z).toRingHom ↔ _
    rw [Ideal.map_le_iff_le_comap]
    change (∀ P ∈ Q, aeval z (framePull 1 (segreChange idx f) P) = 0) ↔ _
    simp only [framePull_eval]
  unfold groupRel
  rw [pull]
  change (fun j : Fin 1 × Fin n => (segreChange idx f).symm w j.2) ∈ zeroLocus Ω Q ↔ _
  rw [ew,map_smul,LinearEquiv.symm_apply_apply]
  exact group_zero_scale Q hom (fun j => v j.2) _ (mul_ne_zero (mul_ne_zero hs ht) hu)

end Q473Plus.Effect.Atlas.Query


