import Q473StrataOpenTransfer86
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
theorem treeOfComponentLiftsNative09 {K : Type} [Field K] {ι : Type} [Fintype ι]
    (a : Ranked K) (c : ι → Ranked K) (m : ι → ℕ)
    (Y : ι → Scheme.{0}) (i : ∀ u, Y u ⟶ a.family.B)
    (eq : ∀ u, (c u).family = a.family.rebase (i u))
    (cover : ∀ b, a.family.valid b →
      ∃ u, ∃ y : Spec (CommRingCat.of K) ⟶ Y u, y ≫ i u = b)
    (trees : ∀ u, Tree (c u) (m u)) :
    Tree a (∑ u, m u) := by
  classical
  refine Tree.node a (.finite (∑ u, m u)) ?_ (fun _ => none) (∑ u, m u) rfl ?_
  · rintro j ⟨b,hb,⟨e⟩⟩
    obtain ⟨u,y,hy⟩ := cover b hb
    have occ : (c u).family.occurs j := by
      rw [eq u]
      exact a.family.rebaseOccurs (i u) hb y hy e
    obtain ⟨z,hz,⟨v⟩⟩ := occ
    obtain ⟨fin,le⟩ := (trees u).sound z hz
    letI := fin
    have h : j ≤ m u := le_trans
      (by simpa using Nat.card_le_card_of_injective v v.injective) le
    exact .finite (h.trans (Finset.single_le_sum (f := m)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)))
  · intro z hz
    cases hz
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
