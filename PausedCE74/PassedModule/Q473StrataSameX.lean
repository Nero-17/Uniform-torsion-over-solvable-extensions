import ComponentParentOpen68
import Q473StrataSameW
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem sameComponentAffine72 {K : Type} [Field K] [Encodable K] [DecidableEq K]
    (a : Ranked K) (ha : AtlasLocal a) [IsIntegral a.family.B]
    {I : Type*} [Finite I] (η : a.family.B)
    (generic : ∀ D : Set ↥a.family.B, IsOpen D → D.Nonempty → η ∈ D)
    (parent : a.family.B.Opens) (mem : η ∈ parent)
    (V : I → Set ↥a.family.X) (opened : ∀ i, IsOpen (V i))
    (sep : ∀ i j, i ≠ j → ∀ x, a.family.π x = η → x ∈ V i → x ∉ V j)
    (pieces : ∀ i j, i ≠ j → ∃ s : Finset (Set ↥a.family.B × Set ↥a.family.B),
      (∀ t ∈ s, IsOpen t.1 ∧ IsClosed t.2) ∧
      a.family.π '' (V i ∩ V j) = ⋃ t ∈ s, t.1 ∩ t.2) :
    ∃ U : a.family.B.Opens, η ∈ U ∧ IsAffineOpen U ∧ U ≤ parent ∧ IsIntegral U ∧
      (∀ i j, i ≠ j → ∀ x, a.family.π x ∈ U → x ∈ V i → x ∉ V j) ∧
      (∀ x : a.family.X, a.family.π x ∉ parent ∨
        a.family.π x ∈ (parent : Set ↥a.family.B) \ (U : Set ↥a.family.B) ∨
        (a.family.π x ∈ U ∧ ((∃! i, x ∈ V i) ∨ ∀ i, x ∉ V i))) ∧
      ∃ b : Ranked K, b.family = a.family.rebase U.ι ∧ b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b := by
  classical
  obtain ⟨W,ow,mw,sub,_,_,disj,_⟩ := componentParentOpen68 a.family.π
    a.family.π.continuous η generic parent parent.isOpen mem V opened sep pieces
  obtain ⟨U,mu,aff,le,_,integ,_,b,e,hr,hd,localB⟩ :=
    sameFiniteShrink68 a ha (∅ : Finset Unit) (fun _ => parent) ⟨W,ow⟩ η mw (by simp)
  have unique (i j : I) (h : i ≠ j) (x : a.family.X) (hx : a.family.π x ∈ U)
      (hi : x ∈ V i) (hj : x ∈ V j) : False :=
    Set.disjoint_left.mp (disj i j h) ⟨hi,le hx⟩ ⟨hj,le hx⟩
  refine ⟨U,mu,aff,fun _ h => sub (le h),integ,unique,?_,b,e,hr,hd,localB⟩
  intro x
  by_cases hp : a.family.π x ∈ parent
  · refine Or.inr ?_
    by_cases hu : a.family.π x ∈ U
    · refine Or.inr ⟨hu,?_⟩
      by_cases h : ∃ i, x ∈ V i
      · obtain ⟨i,hi⟩ := h
        exact Or.inl ⟨i,hi,fun j hj => Classical.byContradiction fun ne => unique j i ne x hu hj hi⟩
      · exact Or.inr fun i hi => h ⟨i,hi⟩
    · exact Or.inl ⟨hp,hu⟩
  · exact Or.inl hp

#print axioms sameComponentAffine72
end Q473Plus.Effect.FiniteProof
