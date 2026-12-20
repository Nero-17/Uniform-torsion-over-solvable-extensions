import AtlasGeometryJoin
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {k : Type} [Field k]

def AtlasFiniteSet {X : Scheme.{0}} (S : Set ↥X) : Prop :=
  ∃ (I : Type) (_ : Finite I) (U : I → X.Opens) (Z : I → Closeds X),
    ∀ x, x ∈ S ↔ ∃ i, x ∈ U i ∧ x ∈ Z i

theorem AtlasFiniteSet.pull {X Y : Scheme.{0}} {S : Set ↥X} (h : AtlasFiniteSet (X:=X) S)
    (f : Y ⟶ X) : AtlasFiniteSet (X:=Y) (f ⁻¹' S) := by
  obtain ⟨I,fi,U,Z,eq⟩ := h
  exact ⟨I,fi,fun i => f ⁻¹ᵁ (U i),fun i =>
    ⟨f ⁻¹' (Z i : Set ↥X),(Z i).isClosed.preimage f.continuous⟩,fun y => eq (f y)⟩

structure AtlasRegular (a : Ranked k) : Prop where
  good : a.family.FibreAt ℂ
  t : LocallyOfFiniteType a.family.t
  π : LocallyOfFiniteType a.family.π
  compact : CompactSpace a.family.X
  aff : IsAffine a.family.B
  base : AtlasFiniteSet (X:=a.family.B) a.family.base
  total : AtlasFiniteSet (X:=a.family.X) a.family.total
  dim : topologicalKrullDim ↥(closure a.family.base) < a.d

theorem atlasOnClosure (a : Ranked k) (ha : AtlasRegular a) :
    ∃ b : Ranked k, AtlasRegular b ∧ b.r = a.r ∧ b.d = a.d ∧
      topologicalKrullDim b.family.B < b.d ∧ ∀ n, a.family.occurs n → b.family.occurs n := by
  let Z : Closeds a.family.B := ⟨closure a.family.base,isClosed_closure⟩
  let j := (vanishingIdeal Z).subschemeι
  obtain ⟨b,hb,hr,hd,gb,_,lift⟩ := atlasAnyClosed a Z ha.good
  have dim : topologicalKrullDim b.family.B < b.d := by
    rw [hb,hd]
    exact lt_of_le_of_lt (a.family.closedRebaseDim Z) ha.dim
  have := ha.aff
  have := ha.compact
  have := ha.t
  have := ha.π
  refine ⟨b,⟨gb,?_,?_,?_,?_,?_,?_,?_⟩,hr,hd,dim,?_⟩
  · rw [hb]; exact inferInstanceAs (LocallyOfFiniteType (j ≫ a.family.t))
  · rw [hb]; exact inferInstanceAs (LocallyOfFiniteType (pullback.fst j a.family.π))
  · rw [hb]; exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd j a.family.π)
  · rw [hb]; exact isAffine_of_isAffineHom j
  · rw [hb]; exact ha.base.pull j
  · rw [hb]; exact ha.total.pull (pullback.snd j a.family.π)
  · exact lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) dim
  · rintro n ⟨x,hx,v⟩
    exact lift n ⟨x,⟨hx.1,hx.2,subset_closure hx.2⟩,v⟩

theorem atlasClosureInduction
    (step : ∀ a : Ranked k, AtlasRegular a → topologicalKrullDim a.family.B < a.d →
      ∃ p : Strata (Smaller (measure (fun _ : Ranked k => True)) ⟨a,trivial⟩),
        handles ⟨a,trivial⟩ a.family p ∧ ∀ c ∈ Machine.support p, AtlasRegular c.val.val)
    (a : Ranked k) (ha : AtlasRegular a) : ∃ m, Tree a m := by
  obtain ⟨b,hb,hr,hd,dim,lift⟩ := atlasOnClosure a ha
  obtain ⟨p,hp,sub⟩ := step b hb dim
  have kids : ∀ c ∈ Machine.support p, ∃ n, Tree c.val.val n := by
    intro c hc
    exact atlasClosureInduction step c.val.val (sub c hc)
  obtain ⟨m,t⟩ := Tree.join b p hp kids
  apply Tree.join a (.finite m)
  · intro n h
    obtain ⟨x,hx,⟨e⟩⟩ := lift n h
    obtain ⟨fin,le⟩ := t.sound x hx
    exact .finite (le_trans (by simpa using Nat.card_le_card_of_injective e e.injective) le)
  · intro c hc
    simp [Machine.support] at hc
termination_by (a.r,a.d)
decreasing_by
  change Prod.Lex (· < ·) (· < ·) (c.val.val.r,c.val.val.d) (a.r,a.d)
  rw [← hr,← hd]
  exact c.property
#print axioms atlasClosureInduction
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
