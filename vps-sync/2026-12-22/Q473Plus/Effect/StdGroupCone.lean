import Q473Plus.Effect.StdGroupRelation
import Q473Plus.Effect.ChartSegrePull

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Ω : Type} [Field Ω] {r : ℕ}

def groupCone (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) : Set (Fin r → Ω) :=
  {a | (fun j : Fin 1 × Fin r => a j.2) ∈ zeroLocus Ω P ∧ normalized a}

variable [IsAlgClosed Ω]

theorem groupCone_move (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (hom : P.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin r) Ω))
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) (a : normVectors r Ω) :
    (normFrame f a).val ∈ groupCone (Ideal.map (framePull 1 f).toRingHom P) ↔
    a.val ∈ groupCone P := by
  have pull (z : Fin 1 × Fin r → Ω) :
      z ∈ zeroLocus Ω (Ideal.map (framePull 1 f).toRingHom P) ↔
        Function.uncurry (inFrame f z) ∈ zeroLocus Ω P := by
    rw [mem_zeroLocus_iff,mem_zeroLocus_iff]
    change Ideal.map (framePull 1 f).toRingHom P ≤ RingHom.ker (aeval z).toRingHom ↔ _
    rw [Ideal.map_le_iff_le_comap]
    change (∀ Q ∈ P, aeval z (framePull 1 f Q) = 0) ↔ _
    simp only [framePull_eval]
  obtain ⟨c,hc,e⟩ := normFrame_scale f a
  have h : Function.uncurry (inFrame f (fun j : Fin 1 × Fin r => (normFrame f a).val j.2)) =
      c • (fun j : Fin 1 × Fin r => a.val j.2) := by
    funext j
    change f.symm (normFrame f a).val j.2 = (c • a.val) j.2
    rw [e,map_smul,f.symm_apply_apply]
  simp only [groupCone, Set.mem_ofPred_eq]
  rw [and_iff_left (normFrame f a).property, and_iff_left a.property, pull,h,
    group_zero_scale P hom _ c hc]

noncomputable def groupConeEquiv (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (hom : P.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin r) Ω))
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) :
    ↥(groupCone P) ≃ ↥(groupCone (Ideal.map (framePull 1 f).toRingHom P)) where
  toFun a := ⟨(normFrame f ⟨a.val,a.property.2⟩).val,
    (groupCone_move P hom f ⟨a.val,a.property.2⟩).mpr a.property⟩
  invFun b := ⟨((normFrame f).symm ⟨b.val,b.property.2⟩).val,by
    apply (groupCone_move P hom f ((normFrame f).symm ⟨b.val,b.property.2⟩)).mp
    rw [Equiv.apply_symm_apply]
    exact b.property⟩
  left_inv a := Subtype.ext (congrArg (fun a : normVectors r Ω => a.val)
    ((normFrame f).symm_apply_apply ⟨a.val,a.property.2⟩))
  right_inv b := Subtype.ext (congrArg (fun a : normVectors r Ω => a.val)
    ((normFrame f).apply_symm_apply ⟨b.val,b.property.2⟩))

end Q473Plus.Effect.Atlas.Query


