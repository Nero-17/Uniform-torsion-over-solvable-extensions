import A1010

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry

theorem projection_bound_canonical_children {K : Type} [Field K]
    (F : Payload.GeometricFamily K) (n : ℕ)
    (V : ∀ i, Set ↥(F.powers.W i))
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ F.powers.W n,
      z ≫ F.powers.q n ≫ F.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ V n)
    (B M : ℕ)
    (baseBound : ∀ k, (F.powers.basePart V).occurs k → k ≤ B)
    (childBound : ∀ i < n, ∀ k, (F.powers.fibrePart V i).occurs k → k ≤ M)
    (m : ℕ) (hm : F.occurs m) : m ≤ max B M := by
  by_cases h : m ≤ M
  · exact h.trans (le_max_right _ _)
  let family : ℕ → Payload.GeometricFamily K
    | 0 => F
    | 1 => F.powers.basePart V
    | i + 2 => F.powers.fibrePart V i
  let fs := (List.range n).map (fun i => i + 2)
  have len : fs.length = n := by simp [fs]
  have child : ∀ i < fs.length, family (fs[i]?.getD 1) = F.powers.fibrePart V i := by
    intro i hi
    have hin : i < n := len ▸ hi
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    simp [fs, family, hin]
  apply le_trans _ (le_max_left B M)
  apply baseBound
  refine projection_exceptional_sample family 0 1 fs V rfl child ?_ M m ?_
    (Nat.lt_of_not_ge h) hm
  · change ∀ z : Spec (CommRingCat.of K) ⟶ F.powers.W fs.length,
      z ≫ F.powers.q fs.length ≫ F.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ V fs.length
    rw [len]
    exact avoid
  · intro i hi k hk
    rw [child i hi] at hk
    exact childBound i (by omega) k hk

end Q473Plus.Effect.FiniteProof
