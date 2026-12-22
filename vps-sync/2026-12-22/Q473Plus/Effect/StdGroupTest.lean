import Q473Plus.Effect.StdGroupTotal
import Q473Plus.Effect.StdGroupInside
import Q473Plus.Effect.StdGroupPower
import Q473Plus.Effect.ChartQuant
namespace Q473Plus.Effect.Atlas.Query
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}
    (one : R) (P : Query R (Fin r ⊕ I)) (G : Query R (Fin r ⊕ Fin r ⊕ Fin r ⊕ I))

def groupDivisible (n : ℕ) : Query R I :=
  allPt (normPoint one P) id <|
  somePt (normPoint one P) Sum.inr (groupPower one P G n)

theorem groupDivisible_spec (c : R → k) (x : I → Ω) [AddCommGroup (normCarrier c P x)]
    (graph : ∀ a b d : normCarrier c P x,
      holds c G (Sum.elim a.val (Sum.elim b.val (Sum.elim d.val x))) ↔ a + b = d)
    (n : ℕ) :
    holds c (groupDivisible one P G n) x ↔
      Function.Surjective fun a : normCarrier c P x => n • a := by
  rw [groupDivisible,allPt_spec]
  apply forall_congr'
  intro b
  rw [somePt_spec]
  apply exists_congr
  exact fun a => groupPower_spec one P G c x graph n a b

def stdGroupTest (D : ℕ) : Query R I :=
  .both (groupInside one P G) (.both (totalGroupQuery one P G)
    (chartAll one fun i : Fin D => groupDivisible one P G (i.val+1)))

set_option maxHeartbeats 1400000 in
theorem stdGroupTest_spec (c : R → k) (x : I → Ω) (D : ℕ) :
    holds c (stdGroupTest one P G D) x ↔
    (∀ a b d : Fin r → Ω, normalized a → normalized b → normalized d →
      holds c G (Sum.elim a (Sum.elim b (Sum.elim d x))) →
      a ∈ normCarrier c P x ∧ b ∈ normCarrier c P x ∧ d ∈ normCarrier c P x) ∧
    ∃ _A : AddCommGroup (normCarrier c P x),
      (∀ a b d : normCarrier c P x,
        holds c G (Sum.elim a.val (Sum.elim b.val (Sum.elim d.val x))) ↔ a + b = d) ∧
      ∀ i : Fin D, Function.Surjective fun a : normCarrier c P x => (i.val+1) • a := by
  rw [stdGroupTest,holds,groupInside_spec,holds,totalGroupQuery_spec,chartAll_spec]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨⟨A,g⟩,h⟩
    exact ⟨A,g,fun i => (groupDivisible_spec one P G c x g _).mp (h i)⟩
  · rintro ⟨A,g,h⟩
    exact ⟨⟨A,g⟩,fun i => (groupDivisible_spec one P G c x g _).mpr (h i)⟩
end Q473Plus.Effect.Atlas.Query

