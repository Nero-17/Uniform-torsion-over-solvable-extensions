import Q473Plus.Effect.RankDomain
import Q473Plus.Effect.RankZero
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)

theorem count_positive_domain
    (positive : ∀ a : Subtype P, 0 < a.val.r → 0 < a.val.d →
      ∃ s : Strata (Smaller (measure P) a), ∀ k, a.val.family.occurs k →
        Represents (fun c : Smaller (measure P) a => c.val.val.family.occurs) s k) :
    ∃ split : ∀ a, Strata (Smaller (measure P) a),
      ∀ (a : Subtype P) (b : Spec (CommRingCat.of K) ⟶ a.val.family.B),
      a.val.family.valid b → Finite (a.val.family.points b) ∧
        Nat.card (a.val.family.points b) ≤ countFamilies (measure P) split a := by
  have allCases (a : Subtype P) :
      ∃ s : Strata (Smaller (measure P) a), ∀ k, a.val.family.occurs k →
        Represents (fun c : Smaller (measure P) a => c.val.val.family.occurs) s k := by
    by_cases h : a.val.r = 0 ∨ a.val.d = 0
    · refine ⟨.finite 0,?_⟩
      intro k hk
      cases empty_split a.val h k hk with
      | finite le => exact .finite le
    exact positive a (by omega) (by omega)
  choose split sound using allCases
  exact ⟨split,fun a _ hb => count_domain P split sound a hb⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

