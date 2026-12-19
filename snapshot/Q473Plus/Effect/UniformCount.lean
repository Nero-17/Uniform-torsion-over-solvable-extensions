import Q473Plus.Effect.HomologyTorsion
import Q473Plus.Effect.CubeVolume
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open Q473Plus.Exact Q473Plus.Exact.Words
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields Q473Plus.Lie Q473Plus.Lie.Greenberg CornerTransport
open Q473Plus.Lie.Grid.Model
open Q473.Division Q473.GroupTheory Q473.Rank


open Q473.Polar Coleman Matrix
theorem uniform_marked_count
    (count : ℕ → ℕ → ℕ)
    (eligible : ∀ {K : Type} [Field K], AbelianVariety K → ℕ → Prop)
    (models : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
          eligible W.variety b)
    (perDimension : ∀ m b : ℕ, ∀ {K : Type} [Field K]
      (A : AbelianVariety K), A.dim = m → eligible A b → markedHomology A (count m b)) :
    ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
          markedHomology W.variety (count W.variety.dim b) := by
  intro a b j hj
  obtain ⟨B, he, P, W, hW⟩ := models a b j hj
  exact ⟨B, he, P, W, perDimension W.variety.dim b W.variety rfl hW⟩
end Q473Plus.Effect.RankTables
