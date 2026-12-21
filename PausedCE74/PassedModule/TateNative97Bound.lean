import TateNative97Cosets
import TateNative58Degree
namespace Q473Plus.Effect.RankTables

theorem fieldImageIndex97 {F Ω B : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    [Group B] (q : (Ω ≃ₐ[F] Ω) →* B) (hq : Function.Surjective q)
    (K : IntermediateField F Ω) [FiniteDimensional F K] :
    (K.fixingSubgroup.map q).index ≤ Module.finrank F K := by
  have he : Module.finrank F K = K.fixingSubgroup.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index Ω]
  letI : K.fixingSubgroup.FiniteIndex := ⟨by rw [← he]; exact Module.finrank_pos.ne'⟩
  exact (imageIndexLe97 q hq K.fixingSubgroup).trans_eq he.symm

end Q473Plus.Effect.RankTables
