import Q473Plus.Effect.CubeTorsion
import Q473Plus.Effect.AtlasEnumeration

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Main Q473Plus.Effect.Atlas

def uniformPresentationCount {R : Type} [Encodable R] (one : R) (p : ℕ → ℕ)
    (check : ∀ m, PresentationCode R (p m) → Bool)
    (witness : ∀ m, ∃ c, check m c = true) (m d : ℕ) : ℕ :=
  presentationBound one (check m) (witness m) m d

theorem presentation_positive {R : Type} [Encodable R] (one : R) (p : ℕ → ℕ)
    (check : ∀ m, PresentationCode R (p m) → Bool)
    (witness : ∀ m, ∃ c, check m c = true)
    (models : ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4)
        (localCheck : PresentationCode R (p W.variety.dim) → Bool)
        (h : ∃ c, localCheck c = true),
        (∀ c, localCheck c = true ↔ check W.variety.dim c = true) ∧
        markedHomology W.variety (presentationBound one localCheck h W.variety.dim b)) :
    ∀ a b, ∀ j : ProductEntry a b, 0 < j.variety.dim →
      ∃ (B : AbelianVariety j.K) (_ : B.dim = j.variety.dim)
        (P : BinaryProduct j.variety B) (W : FinitePower P.variety 4),
        markedHomology W.variety (uniformPresentationCount one p check witness W.variety.dim b) := by
  intro a b j hj
  obtain ⟨B,hB,P,W,test,h,agree,marked⟩ := models a b j hj
  have eq : test = check W.variety.dim := by
    funext c
    exact Bool.eq_iff_iff.mpr (agree c)
  subst test
  exact ⟨B,hB,P,W,marked⟩

end Q473Plus.Effect.RankTables

