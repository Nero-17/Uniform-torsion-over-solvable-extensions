import AtlasRegularLocal
import AtlasLocalClosed
import Q473Plus.Effect.ClosedChild
import Q473Plus.Effect.SmoothPower
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
theorem smoothBaseTree {k : Type} [Field k] [CharZero k] (a : Ranked k) (ha : AtlasLocal a)
    [IsIntegral a.family.B] {D : ℕ} (dim : topologicalKrullDim a.family.B ≤ D) (lt : D < a.d)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    (solve : ∀ (V : a.family.B.Opens), Nonempty V → IsAffineOpen V →
      ∀ b : Ranked k, b.family = a.family.rebase V.ι → b.r = a.r → b.d = a.d →
      AtlasLocal b → Smooth b.family.t → ∃ n, Tree b n) : ∃ m, Tree a m := by
  classical
  have := ha.t
  have : IsDominant a.family.t := by
    constructor
    intro x
    obtain ⟨b⟩ := (inferInstance : Nonempty a.family.B)
    exact subset_closure ⟨b,Subsingleton.elim _ _⟩
  obtain ⟨V,nv,aff,sm⟩ := (dominant_nonempty_smooth a.family.t
    (𝟙 (Spec (CommRingCat.of k)))).mp this
  have ne : (V : Set a.family.B).Nonempty := by obtain ⟨x⟩ := nv; exact ⟨_,x.property⟩
  obtain ⟨b,eq,hr,hd,reg⟩ := atlasBaseOpen a ha V aff
  obtain ⟨m,tm⟩ := solve V nv aff b eq hr hd reg.toLocal (by rw [eq]; exact sm)
  let c := a.closedOpenChild V D lt dim ne
  have ec := a.closedOpenChild_family V D lt dim ne
  have hc : AtlasLocal c.val := ha.closed _ ec (complement_dim_lt dim V.isOpen ne)
  obtain ⟨n,tn⟩ := ih c hc
  apply Tree.join a (.finite (max m n))
  · rintro j ⟨x,hx,⟨e⟩⟩
    by_cases h : x (IsLocalRing.closedPoint k) ∈ V
    · obtain ⟨y,hy⟩ := lift_open_field_point V x h
      have occ : b.family.occurs j := by
        rw [eq]
        exact a.family.rebaseOccurs V.ι hx y hy e
      obtain ⟨z,hz,⟨v⟩⟩ := occ
      obtain ⟨fin,le⟩ := tm.sound z hz
      exact .finite (le_trans (by simpa using Nat.card_le_card_of_injective v v.injective)
        (le.trans (le_max_left m n)))
    · have occ : c.val.family.occurs j := by
        change (a.closedOpenChild V D lt dim ne).val.family.occurs j
        rw [ec]
        exact a.family.closedRebaseOccurs _ hx h e
      obtain ⟨z,hz,⟨v⟩⟩ := occ
      obtain ⟨fin,le⟩ := tn.sound z hz
      exact .finite (le_trans (by simpa using Nat.card_le_card_of_injective v v.injective)
        (le.trans (le_max_right m n)))
  · intro z hz
    simp [Machine.support] at hz
#print axioms smoothBaseTree
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
