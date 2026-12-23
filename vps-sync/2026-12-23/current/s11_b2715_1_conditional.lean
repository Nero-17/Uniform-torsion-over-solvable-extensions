import Mathlib

namespace Q473.PeriodCover2715
open scoped QuotientGroup
variable {G : Type*} [Group G]
variable (connectedMonodromy domainComponent levelThree : Subgroup G)

noncomputable def tripleAction :=
  (MulAction.toPermHom G (G ⧸ connectedMonodromy)).prod
    ((MulAction.toPermHom G (G ⧸ domainComponent)).prod
      (MulAction.toPermHom G (G ⧸ levelThree)))

theorem kernel_eq_core :
    (tripleAction connectedMonodromy domainComponent levelThree).ker =
      (connectedMonodromy ⊓ domainComponent ⊓ levelThree).normalCore := by
  have h : (tripleAction connectedMonodromy domainComponent levelThree).ker =
      connectedMonodromy.normalCore ⊓ domainComponent.normalCore ⊓ levelThree.normalCore := by
    rw [connectedMonodromy.normalCore_eq_ker, domainComponent.normalCore_eq_ker,
      levelThree.normalCore_eq_ker]
    ext g
    simp only [Subgroup.mem_inf, MonoidHom.mem_ker, tripleAction, MonoidHom.prod_apply,
      and_assoc]
    constructor
    · intro he
      exact ⟨congrArg Prod.fst he, congrArg Prod.fst (congrArg Prod.snd he),
        congrArg Prod.snd (congrArg Prod.snd he)⟩
    · rintro ⟨ha,hb,hc⟩
      exact Prod.ext ha (Prod.ext hb hc)
  rw [h]
  apply le_antisymm
  · apply Subgroup.normal_le_normalCore.mpr
    exact inf_le_inf (inf_le_inf connectedMonodromy.normalCore_le
      domainComponent.normalCore_le) levelThree.normalCore_le
  · have hle := (connectedMonodromy ⊓ domainComponent ⊓ levelThree).normalCore_le
    exact le_inf (le_inf
      (Subgroup.normal_le_normalCore.mpr (hle.trans (inf_le_left.trans inf_le_left)))
      (Subgroup.normal_le_normalCore.mpr (hle.trans (inf_le_left.trans inf_le_right))))
      (Subgroup.normal_le_normalCore.mpr (hle.trans inf_le_right))

theorem simultaneous_cover [connectedMonodromy.FiniteIndex] [domainComponent.FiniteIndex]
    [levelThree.FiniteIndex] :
    ∃ K : Subgroup G, K = (tripleAction connectedMonodromy domainComponent levelThree).ker ∧
      K.Normal ∧ K.FiniteIndex ∧ Finite (G ⧸ K) ∧ MulAction.IsPretransitive G (G ⧸ K) ∧
      K ≤ connectedMonodromy ∧ K ≤ domainComponent ∧ K ≤ levelThree := by
  rw [kernel_eq_core]
  have hle := (connectedMonodromy ⊓ domainComponent ⊓ levelThree).normalCore_le
  exact ⟨_, rfl, inferInstance, inferInstance, inferInstance, inferInstance,
    hle.trans (inf_le_left.trans inf_le_left), hle.trans (inf_le_left.trans inf_le_right),
    hle.trans inf_le_right⟩

end Q473.PeriodCover2715
