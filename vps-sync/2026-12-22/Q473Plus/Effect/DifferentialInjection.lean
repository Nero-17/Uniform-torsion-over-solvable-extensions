import Mathlib

namespace Q473Plus.Effect.Degree
open TensorProduct

variable {k F L ι : Type} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L] [hk : CharZero k]

include hk in
theorem differential_base_injective :
    Function.Injective (KaehlerDifferential.mapBaseChange k F L) := by
  letI : CharZero F := by
    constructor
    intro m n h
    apply Nat.cast_injective (R := k)
    apply (algebraMap k F).injective
    simpa only [map_natCast] using h
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F L
  letI : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range (Subtype.val : s → L))) L :=
    hs.isAlgebraic_field
  letI : Algebra.FormallySmooth F L :=
    Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k F L x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

include hk in
theorem differential_independent (v : ι → KaehlerDifferential k F)
    (hv : LinearIndependent F v) :
    LinearIndependent L (fun i => KaehlerDifferential.map k k F L (v i)) := by
  let f : ι → hv.linearIndepOn_id.extend (Set.subset_univ (Set.range v)) :=
    fun i => ⟨v i, Module.Basis.subset_extend hv.linearIndepOn_id (Set.mem_range_self i)⟩
  have hf : Function.Injective f := fun _ _ h => hv.injective (congrArg Subtype.val h)
  have li : LinearIndependent L (fun i => (1 : L) ⊗ₜ[F] v i) := by
    have h := ((Module.Basis.extend hv.linearIndepOn_id).baseChange L).linearIndependent.comp f hf
    simpa only [Function.comp_def, Module.Basis.baseChange_apply, Module.Basis.extend_apply_self,
      f] using h
  refine linearIndependent_iff'.mpr fun s g h => linearIndependent_iff'.mp li s g ?_
  apply differential_base_injective (k := k) (F := F) (L := L)
  simpa only [map_sum, map_smul, KaehlerDifferential.mapBaseChange_tmul, one_smul, map_zero]
    using h

end Q473Plus.Effect.Degree

