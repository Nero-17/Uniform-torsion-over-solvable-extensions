import Q473Plus.Effect.StandardChart
import Q473Plus.Effect.ConeDegree
import Q473Plus.Effect.ChartGeneratedMove

namespace Q473Plus.Effect.RankTables.StandardChart
open MvPolynomial Q473Plus.Effect.Atlas.Query
variable {r d q : ℕ} {Ω : Type} [Field Ω]

attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1500000 in
theorem cut_move [IsAlgClosed Ω] (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) (h : Cut P d q) :
    Cut (Ideal.map (framePull 1 f).toRingHom P) d q := by
  classical
  obtain ⟨proper,rad,hom,dim,trunc⟩ := h
  let Q := Ideal.map (framePull 1 f).toRingHom P
  have back (a : MvPolynomial (Fin 1 × Fin r) Ω) (ha : a ∈ Q) :
      framePull 1 f.symm a ∈ P := by
    have inv : (framePull 1 f.symm).toRingHom.comp (framePull 1 f).toRingHom =
        RingHom.id (MvPolynomial (Fin 1 × Fin r) Ω) := by
      apply RingHom.ext
      exact framePull_inverse f
    have he := Ideal.mem_map_of_mem (framePull 1 f.symm).toRingHom ha
    unfold Q at he
    rw [Ideal.map_map,inv,Ideal.map_id] at he
    exact he
  have forward (a : MvPolynomial (Fin 1 × Fin r) Ω) (ha : framePull 1 f.symm a ∈ P) :
      a ∈ Q := by
    have he : framePull 1 f (framePull 1 f.symm a) ∈ Q :=
      Ideal.mem_map_of_mem (framePull 1 f).toRingHom ha
    simpa only [show framePull 1 f (framePull 1 f.symm a) = a from framePull_inverse f.symm a] using he
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro ht
    have h1 := back 1 (by unfold Q; rw [ht]; exact Submodule.mem_top)
    rw [map_one] at h1
    apply proper
    exact top_unique fun x _ => by simpa using Ideal.mul_mem_left P x h1
  · intro a ha
    obtain ⟨n,hn⟩ := ha
    apply forward
    apply rad
    exact ⟨n,by rw [← map_pow]; exact back _ hn⟩
  · intro n a ha
    let b := framePull 1 f.symm a
    have hb : b ∈ P := back a ha
    have he : a = ∑ i ∈ Finset.range (b.totalDegree+1),
        framePull 1 f (homogeneousComponent i b) := by
      rw [← map_sum,sum_homogeneousComponent]
      exact (framePull_inverse f.symm a).symm
    change (decomposition.decompose' a n : MvPolynomial (Fin 1 × Fin r) Ω) ∈ Q
    rw [decomposition.decompose'_apply]
    rw [he,map_sum]
    apply Ideal.sum_mem
    intro i _
    have hi := framePull_degree f _ (homogeneousComponent_mem i b)
    have hm : framePull 1 f (homogeneousComponent i b) ∈ Q :=
      Ideal.mem_map_of_mem (framePull 1 f).toRingHom (homogeneousComponent_mem_of_mem hom hb i)
    rw [homogeneousComponent_of_mem hi]
    split
    · exact hm
    · exact Ideal.zero_mem _
  · rw [← framePull_hilbert f P d]
    exact dim
  · intro n hn a ha hdeg
    have hm := trunc n hn _ (back a ha) (framePull_degree f.symm a hdeg)
    have he : framePull 1 f (framePull 1 f.symm a) ∈ degreeSpan Q d :=
      degreeSpan_map_le P d f (Ideal.mem_map_of_mem (framePull 1 f).toRingHom hm)
    simpa only [show framePull 1 f (framePull 1 f.symm a) = a from framePull_inverse f.symm a] using he
end Q473Plus.Effect.RankTables.StandardChart




