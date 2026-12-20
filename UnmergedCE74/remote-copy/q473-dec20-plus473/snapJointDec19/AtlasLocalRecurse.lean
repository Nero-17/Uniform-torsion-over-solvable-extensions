import AtlasClosedRecurse
import AtlasLocalDrop

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry PrimeSpectrum Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {K : Type} [Field K]

theorem atlasLocalRecurse (a : Ranked K) {Y : Scheme.{0}}
    (j : Y ⟶ a.family.X) [IsClosedImmersion j]
    (Z : Set ↥a.family.B) (im : Set.range (j ≫ a.family.π) ⊆ Z)
    {D : ℕ} (hd : D < a.d) (small : topologicalKrullDim ↥Z < D)
    (cl : IsClosed Z) (ha : AtlasLocal a)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m) :
    ∃ p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩),
      handles ⟨a,trivial⟩ {a.family with total := a.family.total ∩ Set.range j} p ∧
      ∀ c ∈ Machine.support p, ∃ m, Tree c.val.val m := by
  obtain ⟨b,hb,hr,hd'⟩ := atlasClosedRank a j
  have gb : AtlasLocal b := ha.immersion j hb hd'
  have h : ∃ W : Set ↥b.family.B, Set.range b.family.π ⊆ W ∧
      topologicalKrullDim ↥W < D ∧ IsClosed W := by
    rw [hb]
    exact ⟨Z,im,small,cl⟩
  obtain ⟨W,hW,dW,cW⟩ := h
  obtain ⟨c,gc,lift⟩ := atlasLocalDrop b W hW (hd.trans_eq hd'.symm) dW cW gb
  rw [hb] at lift
  have less := c.property
  change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (b.r,b.d) at less
  rw [hr,hd'] at less
  let u : Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩ :=
    ⟨⟨c.val,trivial⟩,less⟩
  refine ⟨.recurse u,fun n h => .recurse (lift n (atlasClosedSamples a.family j n h)),?_⟩
  intro v hv
  have eq : v = u := by simpa [Machine.support] using hv
  subst v
  exact ih ⟨c.val,less⟩ gc

#print axioms atlasLocalRecurse
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
