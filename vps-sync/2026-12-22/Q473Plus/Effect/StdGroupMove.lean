import Q473Plus.Effect.StdGroupData
import Q473Plus.Effect.StdGroupTransport
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {r n D : ℕ}

set_option maxHeartbeats 2000000 in
theorem groupData_move (idx : Fin n ≃ TripleIndex r)
    (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (Q : Ideal (MvPolynomial (Fin 1 × Fin n) Ω))
    (hp : P.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin r) Ω))
    (hq : Q.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin n) Ω))
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) (h : groupData idx D P Q) :
    groupData idx D (Ideal.map (framePull 1 f).toRingHom P)
      (Ideal.map (framePull 1 (segreChange idx f)).toRingHom Q) := by
  constructor
  · intro a b d ha hb hd
    have aux (u v w : normVectors r Ω) :
        groupRel idx (Ideal.map (framePull 1 (segreChange idx f)).toRingHom Q) u.val v.val w.val →
        u.val ∈ groupCone (Ideal.map (framePull 1 f).toRingHom P) ∧
        v.val ∈ groupCone (Ideal.map (framePull 1 f).toRingHom P) ∧
        w.val ∈ groupCone (Ideal.map (framePull 1 f).toRingHom P) := by
      obtain ⟨i,rfl⟩ := (normFrame f).surjective u
      obtain ⟨j,rfl⟩ := (normFrame f).surjective v
      obtain ⟨k,rfl⟩ := (normFrame f).surjective w
      rw [groupRel_move idx Q hq f,groupCone_move P hp f,groupCone_move P hp f,
        groupCone_move P hp f]
      exact h.1 _ _ _ i.property j.property k.property
    exact aux ⟨a,ha⟩ ⟨b,hb⟩ ⟨d,hd⟩
  · refine std_group_transport_divisible (groupConeEquiv P hp f)
      (fun a b d => groupRel idx Q a.val b.val d.val)
      (fun a b d => groupRel idx (Ideal.map (framePull 1 (segreChange idx f)).toRingHom Q)
        a.val b.val d.val) ?_ D h.2
    intro a b d
    exact groupRel_move idx Q hq f ⟨a.val,a.property.2⟩ ⟨b.val,b.property.2⟩ ⟨d.val,d.property.2⟩
end Q473Plus.Effect.Atlas.Query

