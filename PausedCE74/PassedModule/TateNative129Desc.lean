import TateNative126Product
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
namespace Q473Plus.Effect.RankTables

theorem productDesc129 {L : Type} [Field L] {U V : Over (Spec (.of L))}
    (h : V ⟶ U) (eff : ∀ T : Over (Spec (.of L)), EffectiveEpi (prod.fst : T ⨯ V ⟶ T))
    {T Z : Over (Spec (.of L))} (z : T ⨯ U ⟶ Z)
    (hz : ∀ {R} (a b : R ⟶ T ⨯ U), a ≫ prod.fst = b ≫ prod.fst → a ≫ z = b ≫ z) :
    ∃ x : T ⟶ Z, (prod.fst : T ⨯ U ⟶ T) ≫ x = z := by
  let q : T ⨯ V ⟶ T ⨯ U := prod.lift prod.fst (prod.snd ≫ h)
  have hq : q ≫ prod.fst = prod.fst := prod.lift_fst _ _
  letI := eff T
  have comp : ∀ {R} (a b : R ⟶ T ⨯ V), a ≫ prod.fst = b ≫ prod.fst →
      a ≫ q ≫ z = b ≫ q ≫ z := by
    intro R a b hab
    rw [← Category.assoc, ← Category.assoc]
    apply hz
    rw [Category.assoc, Category.assoc, hq, hab]
  let x := EffectiveEpi.desc (prod.fst : T ⨯ V ⟶ T) (q ≫ z) comp
  have fac : (prod.fst : T ⨯ V ⟶ T) ≫ x = q ≫ z :=
    EffectiveEpi.fac _ _ comp
  letI := eff (T ⨯ U)
  refine ⟨x, (cancel_epi (prod.fst : (T ⨯ U) ⨯ V ⟶ T ⨯ U)).mp ?_⟩
  let r : (T ⨯ U) ⨯ V ⟶ T ⨯ V := prod.lift (prod.fst ≫ prod.fst) prod.snd
  have hr : r ≫ prod.fst = prod.fst ≫ prod.fst := prod.lift_fst _ _
  rw [← Category.assoc, ← hr, Category.assoc, fac, ← Category.assoc]
  apply hz
  rw [Category.assoc, hq, hr]

end Q473Plus.Effect.RankTables
