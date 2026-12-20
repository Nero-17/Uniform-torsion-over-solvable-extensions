import AtlasPowerChildren
import AtlasStrat22Rank

namespace Q473Plus.Effect.FiniteProof.Strat22
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags

set_option maxHeartbeats 2400000

theorem sampleDropChild {K : Type} [Field K] {G : GeometricFamily K}
    (good : Good G)
    (ih : ∀ H : GeometricFamily K, Good H →
      Prod.Lex (· < ·) (· < ·) (size H) (size G) →
      ∃ M : ℕ, ∀ m, H.occurs m → m ≤ M) :
    ∃ a : Ranked K, a.family = G ∧ AtlasLocal a ∧ a.rank = size G ∧
      ∀ (n : ℕ) (s : Stage a n) (h : s.Valid), ∃ M : ℕ,
        ∀ z : Option (Fin n), ∀ m,
          (s.realizedBranch h z).val.family.occurs m → m ≤ M := by
  classical
  obtain ⟨a, e, ha, rank⟩ := attained good
  refine ⟨a, e, ha, rank, ?_⟩
  intro n s h
  have bounds (z : Option (Fin n)) : ∃ M : ℕ, ∀ m,
      (s.realizedBranch h z).val.family.occurs m → m ≤ M := by
    have loc : AtlasLocal (s.realizedBranch h z).val := by
      cases z with
      | none => exact Stage.atlasBase ha s h
      | some i => exact Stage.atlasPower ha s h i
    obtain ⟨hg, lt⟩ := smaller rank (s.realizedBranch h z) rfl loc
    exact ih _ hg lt
  choose bound hb using bounds
  refine ⟨Finset.univ.sup bound, ?_⟩
  intro z m hm
  exact (hb z m hm).trans (Finset.le_sup (f := bound) (Finset.mem_univ z))

end Q473Plus.Effect.FiniteProof.Strat22
