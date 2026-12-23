import s11_b2715_1_conditional
import s11_b2715_2_component
import s11_b2715_2_level3

namespace Q473.PeriodCover2715
open scoped QuotientGroup
open MulAction

theorem jointKernel {G F X : Type*} [Group G] [Group F] [Finite F]
    [MulAction G X] {n : ℕ} (c : G →* F) (x : X) (hx : (orbit G x).Finite)
    (R : G →* Matrix.GeneralLinearGroup (Fin n) ℤ) :
    ∃ K : Subgroup G,
      K = (tripleAction c.ker (stabilizer G x) (LevelThree2715.levelThree R)).ker ∧
      K.Normal ∧ K.FiniteIndex ∧ Finite (G ⧸ K) ∧ MulAction.IsPretransitive G (G ⧸ K) ∧
      ∀ g ∈ K, c g = 1 ∧ g • x = x ∧
        ∀ i j : Fin n, ((R g i j : ℤ) : ZMod 3) =
          (1 : Matrix (Fin n) (Fin n) (ZMod 3)) i j := by
  letI : c.ker.FiniteIndex := inferInstance
  letI : (stabilizer G x).FiniteIndex := (Component2715.componentIndex G x hx).1
  letI : (LevelThree2715.levelThree R).FiniteIndex := LevelThree2715.finiteIndex R
  obtain ⟨K, hK, hn, hi, hf, ht, hc, hs, hr⟩ :=
    simultaneous_cover c.ker (stabilizer G x) (LevelThree2715.levelThree R)
  refine ⟨K, hK, hn, hi, hf, ht, ?_⟩
  intro g hg
  exact ⟨hc hg, hs hg, (LevelThree2715.mem_iff R g).mp (hr hg)⟩

end Q473.PeriodCover2715
