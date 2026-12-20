import CommonSmoothOpen
import SearchCode

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Q473Plus.Effect.FiniteProof
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem smoothBaseSamples19 {k : Type} [Field k] [CharZero k] (a : Ranked k) (ha : AtlasLocal a)
    [IsIntegral a.family.B] {D : ℕ} (dim : topologicalKrullDim a.family.B ≤ D) (lt : D < a.d) :
    ∃ (V : a.family.B.Opens) (b : Ranked k) (c : Smaller rank a),
      Nonempty V ∧ IsAffineOpen V ∧ b.family = a.family.rebase V.ι ∧
      b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b ∧ Smooth b.family.t ∧ AtlasLocal c.val ∧
      ∀ j, a.family.occurs j → b.family.occurs j ∨ c.val.family.occurs j := by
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
  let c := a.closedOpenChild V D lt dim ne
  have ec := a.closedOpenChild_family V D lt dim ne
  have hc : AtlasLocal c.val := ha.closed _ ec (complement_dim_lt dim V.isOpen ne)
  refine ⟨V,b,c,nv,aff,eq,hr,hd,reg.toLocal,by rw [eq]; exact sm,hc,?_⟩
  rintro j ⟨x,hx,⟨e⟩⟩
  by_cases h : x (IsLocalRing.closedPoint k) ∈ V
  · obtain ⟨y,hy⟩ := lift_open_field_point V x h
    left
    rw [eq]
    exact a.family.rebaseOccurs V.ι hx y hy e
  · right
    change (a.closedOpenChild V D lt dim ne).val.family.occurs j
    rw [ec]
    exact a.family.closedRebaseOccurs _ hx h e

theorem smoothBaseChecks19 {k : Type} [Field k] {a b c : Ranked k}
    (cover : ∀ j, a.family.occurs j → b.family.occurs j ∨ c.family.occurs j)
    {α : Type} (occ : α → ℕ → Prop) (x l r : α)
    (parent : ∀ j, occ x j → a.family.occurs j)
    (hl : ∀ j, b.family.occurs j → occ l j)
    (hr : ∀ j, c.family.occurs j → occ r j)
    (j : ℕ) (hj : occ x j) :
    sampleCheck occ j (.restrict [l,r]) ∧ sampleCheck occ j (.split l r) := by
  rcases cover j (parent j hj) with h | h
  · exact ⟨⟨l,by simp,hl j h⟩,⟨j,0,.inr (hl j h),.inl rfl,by simp⟩⟩
  · exact ⟨⟨r,by simp,hr j h⟩,⟨0,j,.inl rfl,.inr (hr j h),by simp⟩⟩

#print axioms smoothBaseSamples19
#print axioms smoothBaseChecks19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
