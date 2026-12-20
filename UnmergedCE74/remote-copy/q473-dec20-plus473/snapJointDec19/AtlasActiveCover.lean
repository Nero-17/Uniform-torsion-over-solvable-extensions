import AtlasLocallyClosed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem atlasActiveCover {k : Type} [Field k] (a : Ranked k)
    (good : a.family.FibreAt ℂ)
    {ι : Type} [Finite ι] (U : ι → a.family.X.Opens) (Z : ι → Closeds a.family.X)
    (cover : ∀ x : a.family.X, x ∈ a.family.total ∩ a.family.π ⁻¹' a.family.base ↔
      ∃ i, x ∈ U i ∧ x ∈ Z i)
    (piece : ∀ (Y : Scheme.{0}) (j : Y ⟶ a.family.X), IsImmersion j →
      Set.range j ⊆ a.family.total ∩ a.family.π ⁻¹' a.family.base →
      (∀ b, topologicalKrullDim ↥((j ≫ a.family.π) ⁻¹' {b}) < a.r) →
      ∀ c : Ranked k, c.family = ⟨Y,a.family.B,j ≫ a.family.π,a.family.t,
          a.family.base,Set.univ⟩ → c.r = a.r → c.d = a.d → ComplexPromised c →
        ∃ n, Tree c n) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  classical
  letI : Fintype ι := Fintype.ofFinite _
  let T := fun i => (U i : Set ↥a.family.X) ∩ (Z i : Set ↥a.family.X)
  have parts (i : ι) : ∃ m : ℕ, ∀ n, ({a.family with total := T i} : GeometricFamily k).occurs n → n ≤ m := by
    have active : T i ⊆ a.family.total ∩ a.family.π ⁻¹' a.family.base :=
      fun x h => (cover x).mpr ⟨i,h⟩
    obtain ⟨Y,j,im,eq,dim,c,hc,hr,hd,gc,lift⟩ := atlasLocallyClosed a (U i) (Z i) active good
    obtain ⟨m,tree⟩ := piece Y j im (by rw [eq]; exact active) dim c hc hr hd gc
    refine ⟨m,fun n h => ?_⟩
    obtain ⟨b,hb,⟨v⟩⟩ := lift n h
    obtain ⟨fin,le⟩ := tree.sound b hb
    exact le_trans (by simpa using Nat.card_le_card_of_injective v v.injective) le
  choose m bound using parts
  refine atlasFiniteTree a Finset.univ T (fun i => .finite (m i)) ?_ ?_ ?_
  · exact fun i _ n h => .finite (bound i n h)
  · intro b hb y
    have hit : a.family.π (y.val (IsLocalRing.closedPoint k)) ∈ a.family.base := by
      change (y.val ≫ a.family.π) (IsLocalRing.closedPoint k) ∈ a.family.base
      rw [y.property.1]
      exact hb.2
    obtain ⟨i,hi⟩ := (cover _).mp ⟨y.property.2,hit⟩
    exact ⟨i,Finset.mem_univ _,hi⟩
  · intro i _ c hc
    simp [Machine.support] at hc
#print axioms atlasActiveCover
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
