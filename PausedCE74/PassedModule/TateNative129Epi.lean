import TateNative126Product
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables

theorem productEpi129 {L : Type} [Field L] {U V : Over (Spec (.of L))}
    (h : V ⟶ U)
    (eff : ∀ T : Over (Spec (.of L)), EffectiveEpi (prod.fst : T ⨯ V ⟶ T))
    (T : Over (Spec (.of L))) : Epi (prod.fst : T ⨯ U ⟶ T) := by
  letI : EffectiveEpi (prod.fst : T ⨯ V ⟶ T) := eff T
  let u : T ⨯ V ⟶ T ⨯ U := prod.lift prod.fst (prod.snd ≫ h)
  have hu : u ≫ (prod.fst : T ⨯ U ⟶ T) = (prod.fst : T ⨯ V ⟶ T) :=
    prod.lift_fst _ _
  constructor
  intro Z f g he
  apply (cancel_epi (prod.fst : T ⨯ V ⟶ T)).mp
  rw [← hu, Category.assoc, Category.assoc, he]

end Q473Plus.Effect.RankTables
