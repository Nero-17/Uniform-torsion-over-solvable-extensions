import Q473Plus.Effect.LiveIndices
namespace Q473Plus.Effect.Payload
open MvPolynomial Atlas
variable {K : Type} [Field K] [Encodable K] [DecidableEq K] {n : ℕ}
  (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

theorem nonemptyTest_geometric (E : List (Formula K (Fin n))) :
    (nonemptyTest E).val = true ↔ ∃ x : Fin n → Ω, ∀ u ∈ E, chartExpression x u = 0 := by
  rw [(nonemptyTest E).property]
  constructor
  · intro h
    obtain ⟨J,hJ,le⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨f,hf⟩ := affine_point (K := K) Ω J
    have e : aeval (R := K) (fun i => f (X i)) = f := by ext i; simp
    refine ⟨fun i => f (X i),fun u hu => ?_⟩
    rw [← expression_aeval,e]
    apply RingHom.mem_ker.mp
    change u.poly id ∈ RingHom.ker f.toRingHom
    rw [hf]
    exact le (Ideal.subset_span ⟨u,hu,rfl⟩)
  · rintro ⟨x,hx⟩ ht
    have le : equationIdeal E ≤ RingHom.ker (aeval (R := K) x).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨u,hu,rfl⟩
      exact RingHom.mem_ker.mpr ((expression_aeval x u).trans (hx u hu))
    rw [ht] at le
    have hz : aeval (R := K) x 1 = 0 := RingHom.mem_ker.mp (le Submodule.mem_top)
    exact one_ne_zero ((map_one _).symm.trans hz)

def normalizedPatches (E : List (Formula K (Fin n))) (i : Fin n) :
    List (Formula K (Fin n)) := .sub (.var i) (.coeff 1) :: E

theorem live_normalized (E : List (Formula K (Fin n))) (i : Fin n) :
    i ∈ liveIndices (normalizedPatches E) ↔
      ∃ x : Fin n → Ω, x i = 1 ∧ ∀ u ∈ E, chartExpression x u = 0 := by
  rw [liveIndices,Finset.mem_filter, and_iff_right (Finset.mem_univ _), nonemptyTest_geometric Ω]
  simp only [normalizedPatches,List.forall_mem_cons,chartExpression,map_one,sub_eq_zero]

end Q473Plus.Effect.Payload
