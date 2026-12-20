import AtlasPowerChildren
import AtlasStrat22Rank

namespace Q473Plus.Effect.FiniteProof.Strat22
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 3200000

theorem samplesDropRank {K : Type} [Field K]
    (P : GeometricFamily K → Prop)
    (step : ∀ a : Ranked K, AtlasLocal a → a.rank = size a.family →
      P a.family ∨ ∃ (n : ℕ) (s : Stage a n) (h : s.Valid),
        (∀ z : Option (Fin n), P (s.realizedBranch h z).val.family) → P a.family) :
    ∀ G : GeometricFamily K, Good G → P G := by
  have run : ∀ r d : ℕ, ∀ G : GeometricFamily K, Good G →
      size G = (r,d) → P G := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r outer =>
      intro d
      induction d using Nat.strong_induction_on with
      | ind d inner =>
        intro G good eq
        obtain ⟨a,e,ha,rank⟩ := attained good
        subst G
        rcases step a ha rank with done | ⟨n,s,h,combine⟩
        · exact done
        apply combine
        intro z
        have loc : AtlasLocal (s.realizedBranch h z).val := by
          cases z with
          | none => exact Stage.atlasBase ha s h
          | some i => exact Stage.atlasPower ha s h i
        let H := (s.realizedBranch h z).val.family
        have pair : Good H ∧ Prod.Lex (· < ·) (· < ·) (size H) (size a.family) :=
          smaller rank (s.realizedBranch h z) rfl loc
        obtain ⟨goodH,lt⟩ := pair
        rw [eq] at lt
        obtain ⟨x,y,ex⟩ : ∃ x y, size H = (x,y) :=
          ⟨(size H).1,(size H).2,rfl⟩
        rw [ex] at lt
        cases lt with
        | left _ _ less => exact outer x less y H goodH ex
        | right _ less => exact inner y less H goodH ex
  intro G good
  exact run (size G).1 (size G).2 G good rfl

end Q473Plus.Effect.FiniteProof.Strat22
