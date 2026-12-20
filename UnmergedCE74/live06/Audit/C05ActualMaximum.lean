import FiberStageAllPrefixes
import SamplesEmptyPrefixActualBase

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry

theorem Stage.actualPoolMaximum {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (cost : Option (Fin n) → ℕ)
    (bounds : ∀ i m, (s.actualLabels h (some i)).family.occurs m → m ≤ cost i)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} (hb : a.family.valid b)
    {k : ℕ} (points : Fin k ↪ a.family.points b) :
    k ≤ max (cost none) (Finset.univ.sup (fun i : Fin n => cost (some i))) := by
  by_contra! large
  have small : ∀ i : Fin n, ¬ (s.actualLabels h (some (some i))).family.occurs k := by
    intro i occ
    have hi : cost (some i) ≤ Finset.univ.sup (fun j : Fin n => cost (some j)) :=
      Finset.le_sup (f := fun j : Fin n => cost (some j)) (Finset.mem_univ i)
    exact (not_le_of_gt large) ((bounds (some i) k occ).trans (hi.trans (le_max_right _ _)))
  have down := s.allActualPrefixesAvoid h points hb avoid small
  have bad : ¬ a.family.powers.good s.V points [] := down [] (Nat.zero_le n)
  have base := s.emptyPrefix_actualBase h hb points bad
  exact (not_le_of_gt large) ((bounds none k base.2).trans (le_max_left _ _))

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
