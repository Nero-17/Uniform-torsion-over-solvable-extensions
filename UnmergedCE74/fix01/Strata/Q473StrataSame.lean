import CommonSmoothOpen
import SearchBaseGI

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem sameSmoothOpenOrClosedBound {k : Type} [Field k] [CharZero k]
    (a : Ranked k) (ha : AtlasLocal a) [IsIntegral a.family.B]
    {D : ℕ} (dim : topologicalKrullDim a.family.B ≤ D) (lt : D < a.d)
    (refs : SchemeCitations)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m) :
    (∃ m, Tree a m) ∨
    ∃ (V : a.family.B.Opens) (b : Ranked k), Nonempty V ∧ IsAffineOpen V ∧
      b.family = a.family.rebase V.ι ∧ b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b ∧
      Smooth b.family.t ∧ GeometricallyIntegral b.family.t ∧
      (∃ y, b.family.valid y) ∧ (∀ n, Tree b n → ∃ m, Tree a (max n m)) := by
  classical
  have := ha.t
  have dom : IsDominant a.family.t := by
    constructor
    intro x
    obtain ⟨b⟩ := (inferInstance : Nonempty a.family.B)
    exact subset_closure ⟨b,Subsingleton.elim _ _⟩
  obtain ⟨V,nv,aff,sm⟩ := (dominant_nonempty_smooth a.family.t
    (𝟙 (Spec (CommRingCat.of k)))).mp dom
  have ne : (V : Set a.family.B).Nonempty := by obtain ⟨x⟩ := nv; exact ⟨_,x.property⟩
  obtain ⟨b,eq,hr,hd,reg⟩ := atlasBaseOpen a ha V aff
  have st : Smooth b.family.t := by rw [eq]; exact sm
  have ib : IsIntegral b.family.B := by rw [eq]; exact inferInstanceAs (IsIntegral V)
  let c := a.closedOpenChild V D lt dim ne
  have ec := a.closedOpenChild_family V D lt dim ne
  have hc : AtlasLocal c.val := ha.closed _ ec (complement_dim_lt dim V.isOpen ne)
  obtain ⟨m,tm⟩ := ih c hc
  have glue (n : ℕ) (tn : Tree b n) : Tree a (max n m) := by
    refine Tree.node a (.finite (max n m)) ?_ (fun _ => none) (max n m) rfl ?_
    · rintro j ⟨x,hx,⟨e⟩⟩
      by_cases h : x (IsLocalRing.closedPoint k) ∈ V
      · obtain ⟨y,hy⟩ := lift_open_field_point V x h
        have occ : b.family.occurs j := by
          rw [eq]
          exact a.family.rebaseOccurs V.ι hx y hy e
        obtain ⟨z,hz,⟨v⟩⟩ := occ
        obtain ⟨fin,le⟩ := tn.sound z hz
        exact .finite (le_trans (by simpa using Nat.card_le_card_of_injective v v.injective)
          (le.trans (le_max_left n m)))
      · have occ : c.val.family.occurs j := by
          change (a.closedOpenChild V D lt dim ne).val.family.occurs j
          rw [ec]
          exact a.family.closedRebaseOccurs _ hx h e
        obtain ⟨z,hz,⟨v⟩⟩ := occ
        obtain ⟨fin,le⟩ := tm.sound z hz
        exact .finite (le_trans (by simpa using Nat.card_le_card_of_injective v v.injective)
          (le.trans (le_max_right n m)))
    · intro z hz
      cases hz
  by_cases valid : ∃ y, b.family.valid y
  · exact Or.inr ⟨V,b,nv,aff,eq,hr,hd,reg.toLocal,st,
      ChildTags.validPointIntegral b valid refs,valid,fun n tn => ⟨m,glue n tn⟩⟩
  · left
    refine ⟨max 0 m,glue 0 ?_⟩
    refine Tree.node b (.finite 0) ?_ (fun _ => none) 0 rfl ?_
    · rintro j ⟨x,hx,_⟩
      exact (valid ⟨x,hx⟩).elim
    · intro z hz
      cases hz

#print axioms sameSmoothOpenOrClosedBound
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

