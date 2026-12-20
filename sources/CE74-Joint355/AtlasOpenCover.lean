import AtlasIntegralDominant
import Q473Plus.Effect.OpenPiece
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
variable {K : Type} [Field K]

private theorem unpackOpenTree {b : Ranked K} {m : ℕ} (tree : Tree b m) :
    ∃ p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨b,trivial⟩),
      handles ⟨b,trivial⟩ b.family p ∧
      ∀ c ∈ Machine.support p, ∃ n, Tree c.val.val n := by
  cases tree with
  | node b p h v m run children =>
    refine ⟨p,h,?_⟩
    intro c hc
    obtain ⟨n,hn⟩ := Machine.evalPartial_reads v p run c hc
    exact ⟨n,children c hc n hn⟩

theorem atlasOpenCover (a : Ranked K)
    [NoetherianSpace a.family.B] [CompactSpace a.family.X] [IsLocallyNoetherian a.family.X]
    {D : ℕ} (hd : D < a.d) (dim : topologicalKrullDim a.family.B ≤ D)
    (good : a.family.FibreAt ℂ)
    (ih : ∀ c : Smaller rank a, c.val.family.FibreAt ℂ → ∃ m, Tree c.val m)
    (step : ∀ b : Ranked K, b.r = a.r → b.d = a.d →
      IsIntegral b.family.B → IsIntegral b.family.X → IsAffine b.family.X →
      IsDominant b.family.π → ∀ h : ComplexPromised b, ComplexPromisedStep ⟨b,h⟩) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  classical
  let C := a.family.X.affineCover.finiteSubcover
  let U := fun i : C.I₀ => (C.f i).opensRange
  have aff (i : C.I₀) : IsAffineOpen (U i) := by
    have : IsAffine (C.X i) := by
      unfold C
      erw [a.family.X.affineCover.finiteSubcover_X i]
      apply Scheme.isAffine_affineCover
    exact isAffineOpen_opensRange _
  have cov : iSup U = ⊤ := C.iSup_opensRange
  have parts (i : C.I₀) : ∃ p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩),
      handles ⟨a,trivial⟩ (a.family.openPiece (U i)) p ∧
      ∀ c ∈ Machine.support p, ∃ n, Tree c.val.val n := by
    let j := (U i).ι
    let G := a.family.openPiece (U i)
    have fib : ∀ b ∈ G.base, topologicalKrullDim ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b})) < a.r := by
      intro b hb
      let f : ↥(Subtype.val ⁻¹' G.total : Set ↥(G.π ⁻¹' {b})) →
          ↥(Subtype.val ⁻¹' a.family.total : Set ↥(a.family.π ⁻¹' {b})) := fun x =>
        ⟨⟨j x.val.val,x.val.property⟩,x.property⟩
      have emb : IsInducing f := by
        apply IsInducing.subtypeVal.of_comp_iff.mp
        apply IsInducing.subtypeVal.of_comp_iff.mp
        exact j.isEmbedding.isInducing.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
      exact lt_of_le_of_lt emb.topologicalKrullDim_le (a.fibre_dim b hb)
    let b : Ranked K := ⟨G,a.r,a.d,a.base_dim,fib⟩
    have gb : G.FibreAt ℂ := good.immersion (G := G) j (inferInstanceAs (IsImmersion j))
      (𝟙 a.family.B) (Category.comp_id (j ≫ a.family.π)).symm
    have af : IsAffine b.family.X := aff i
    have noeth : IsLocallyNoetherian b.family.X := LocallyOfFiniteType.isLocallyNoetherian j
    have nb : NoetherianSpace b.family.B := inferInstanceAs (NoetherianSpace a.family.B)
    obtain ⟨m,t,_⟩ := atlasIntegralDominant b hd dim gb ih step
    exact unpackOpenTree t
  choose p hp child using parts
  letI : Fintype C.I₀ := Fintype.ofFinite _
  let T := fun i => a.family.total ∩ (U i : Set ↥a.family.X)
  refine atlasFiniteTree a Finset.univ T p ?_ ?_ (fun i _ => child i)
  · intro i _ n occ
    apply hp i n
    obtain ⟨x,hx,⟨e⟩⟩ := occ
    let f : Fin n ↪ a.family.points x := ⟨fun j => ⟨(e j).val,(e j).property.1,(e j).property.2.1⟩,by
      intro j k he
      apply e.injective
      apply Subtype.ext
      have eq := congrArg (fun z : a.family.points x => z.val) he
      exact eq⟩
    have sample := a.family.sample_openPiece (U i) (b:=x) hx f Finset.univ (fun j _ => (e j).property.2.2)
    simpa using sample
  · intro x hx y
    have mem : y.val (IsLocalRing.closedPoint K) ∈ iSup U := by rw [cov]; trivial
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp mem
    exact ⟨i,Finset.mem_univ _,y.property.2,hi⟩
#print axioms atlasOpenCover
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
