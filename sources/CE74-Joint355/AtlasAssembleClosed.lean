import AtlasClosedCover
import AtlasPromisedTree
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {K : Type} [Field K]

private theorem sameRankPiece (a b : Ranked K) (hr : b.r = a.r) (hd : b.d = a.d)
    {m : ℕ} (tree : Tree b m) :
    ∃ p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩),
      handles ⟨a,trivial⟩ b.family p ∧
      ∀ c ∈ Machine.support p, ∃ n, Tree c.val.val n := by
  cases tree with
  | node b p h v m run children =>
    let f : Smaller (measure (fun _ : Ranked K => True)) ⟨b,trivial⟩ →
        Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩ :=
      widen hr.le (fun _ => hd.le)
    have hs : Machine.support (p.reindex f) = (Machine.support p).map f := by
      clear children run h
      induction p with
      | finite => rfl
      | recurse => rfl
      | add p q h k => simp only [Strata.reindex,Machine.support,h,k,List.map_append]
      | cover d p h => exact h
      | power n b g => simp [Strata.reindex,Machine.support,List.map_ofFn,Function.comp_def]
    refine ⟨p.reindex f,h.move hr.le (fun _ => hd.le),?_⟩
    intro c hc
    rw [hs,List.mem_map] at hc
    obtain ⟨d,hd',rfl⟩ := hc
    obtain ⟨n,hn⟩ := Machine.evalPartial_reads v p run d hd'
    exact ⟨n,children d hd' n hn⟩

theorem atlasAssembleClosed (a : Ranked K) [NoetherianSpace a.family.B]
    (good : a.family.FibreAt ℂ)
    (piece : ∀ Z : Closeds a.family.B, (Z : Set ↥a.family.B) ⊆ closure a.family.base →
      ∀ b : Ranked K, b.family = a.family.closedRebase Z → b.r = a.r → b.d = a.d →
      b.family.FibreAt ℂ → IsIntegral b.family.B → ∃ m, Tree b m) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  classical
  obtain ⟨ι,fi,Z,b,sub,cov,info,_⟩ := atlasClosedCover a good
  have parts (i : ι) : ∃ p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩), handles ⟨a,trivial⟩ (b i).family p ∧ ∀ c ∈ Machine.support p, ∃ n, Tree c.val.val n := by
    obtain ⟨eq,hr,hd,g,ib⟩ := info i
    obtain ⟨m,t⟩ := piece (Z i) (sub i) (b i) eq hr hd g ib
    exact sameRankPiece a (b i) hr hd t
  choose p hp child using parts
  let T := fun i => a.family.total ∩ a.family.π ⁻¹' (Z i : Set ↥a.family.B)
  refine atlasFiniteTree a Finset.univ T p ?_ ?_ (fun i _ => child i)
  · intro i _ n occ
    apply (hp i).padded
    by_cases hn : n = 0
    · exact Or.inl hn
    right
    rw [(info i).1]
    obtain ⟨x,hx,⟨e⟩⟩ := occ
    let y := e ⟨0,Nat.pos_of_ne_zero hn⟩
    have hit : x (IsLocalRing.closedPoint K) ∈ Z i := by
      have h : (y.val ≫ a.family.π) (IsLocalRing.closedPoint K) ∈ Z i := y.property.2.2
      exact (congrArg (fun u : Spec (CommRingCat.of K) ⟶ a.family.B =>
        u (IsLocalRing.closedPoint K) ∈ Z i) y.property.1).mp h
    refine a.family.closedRebaseOccurs (Z i) (b := x) hx hit
      ⟨fun j => ⟨(e j).val,(e j).property.1,(e j).property.2.1⟩,?_⟩
    intro j k he
    apply e.injective
    apply Subtype.ext
    have eq := congrArg (fun z : a.family.points x => z.val) he
    exact eq
  · intro x hx y
    obtain ⟨i,hi⟩ := cov _ hx.2
    refine ⟨i,Finset.mem_univ _,y.property.2,?_⟩
    exact (congrArg (fun u : Spec (CommRingCat.of K) ⟶ a.family.B =>
      u (IsLocalRing.closedPoint K) ∈ Z i) y.property.1).mpr hi
#print axioms atlasAssembleClosed
end Q473Plus.Effect.Payload.GeometricFamily.Ranked


