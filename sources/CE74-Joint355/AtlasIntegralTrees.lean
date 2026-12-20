import AtlasIntegralStep
import Q473Plus.Effect.OpenPiece
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
variable {K : Type} [Field K]

private theorem unpackStepTree {b : Ranked K} {m : ℕ} (tree : Tree b m) :
    ∃ p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨b,trivial⟩),
      handles ⟨b,trivial⟩ b.family p ∧
      ∀ c ∈ Machine.support p, ∃ n, Tree c.val.val n := by
  cases tree with
  | node b p h v m run children =>
    refine ⟨p,h,?_⟩
    intro c hc
    obtain ⟨n,hn⟩ := Machine.evalPartial_reads v p run c hc
    exact ⟨n,children c hc n hn⟩

theorem atlasOpenStepTrees (a : Ranked K)
    [LocallyOfFiniteType a.family.t] [LocallyOfFiniteType a.family.π] [IsAffine a.family.B]
    {D : ℕ} (dim : topologicalKrullDim a.family.B ≤ D)
    (good : a.family.FibreAt ℂ)
    (fibAll : ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r)
    {I : Type} [Finite I] (U : I → a.family.X.Opens)
    (aff : ∀ i, IsAffineOpen (U i)) (cov : iSup U = ⊤)
    (piece : ∀ b : Ranked K, b.r = a.r → b.d = a.d →
      IsAffine b.family.B → LocallyOfFiniteType b.family.t → LocallyOfFiniteType b.family.π →
      topologicalKrullDim b.family.B ≤ D → IsAffine b.family.X → (∀ z, topologicalKrullDim ↥(b.family.π ⁻¹' {z}) < b.r) →
      ComplexPromised b → ∃ n, Tree b n) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  classical
  have parts (i : I) : ∃ p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩),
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
    have whole (z : b.family.B) : topologicalKrullDim ↥(b.family.π ⁻¹' {z}) < b.r := by
      let l : ↥(b.family.π ⁻¹' {z}) → ↥(a.family.π ⁻¹' {z}) :=
        fun x => ⟨j x.val,x.property⟩
      have emb : IsInducing l := by
        apply IsInducing.subtypeVal.of_comp_iff.mp
        exact j.isEmbedding.isInducing.comp IsInducing.subtypeVal
      exact lt_of_le_of_lt emb.topologicalKrullDim_le (fibAll z)
    have ft : LocallyOfFiniteType b.family.π := inferInstanceAs (LocallyOfFiniteType (j ≫ a.family.π))
    obtain ⟨m,t⟩ := piece b rfl rfl (inferInstanceAs (IsAffine a.family.B))
      (inferInstanceAs (LocallyOfFiniteType a.family.t)) ft dim af whole gb
    exact unpackStepTree t
  choose p hp child using parts
  let : Fintype I := Fintype.ofFinite _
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

theorem atlasStepTrees {k : Type} [Field k] (a : Ranked k) [NoetherianSpace a.family.X]
    [LocallyOfFiniteType a.family.t] [LocallyOfFiniteType a.family.π] [IsAffine a.family.B]
    {D : ℕ} (dim : topologicalKrullDim a.family.B ≤ D)
    (good : a.family.FibreAt ℂ)
    {ι κ : Type} [Finite ι] [Finite κ]
    (U : ι → a.family.X.Opens) (Z : ι → Closeds a.family.X)
    (V : κ → a.family.B.Opens) (W : κ → Closeds a.family.B)
    (total : ∀ x : a.family.X, x ∈ a.family.total ↔ ∃ i, x ∈ U i ∧ x ∈ Z i)
    (base : ∀ b : a.family.B, b ∈ a.family.base ↔ ∃ i, b ∈ V i ∧ b ∈ W i)
    (piece : ∀ b : Ranked k, b.r = a.r → b.d = a.d →
      IsAffine b.family.B → LocallyOfFiniteType b.family.t → LocallyOfFiniteType b.family.π →
      topologicalKrullDim b.family.B ≤ D → IsAffine b.family.X → (∀ z, topologicalKrullDim ↥(b.family.π ⁻¹' {z}) < b.r) →
      ComplexPromised b → ∃ n, Tree b n) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  apply atlasNoetherian a good U Z V W total base
  intro Y j im active fib c hc hr hd gc I fi O aff cov
  have all : ∀ z, topologicalKrullDim ↥(c.family.π ⁻¹' {z}) < c.r := by
    rw [hc,hr]
    exact fib
  have cover : ∃ P : I → c.family.X.Opens, (∀ i, IsAffineOpen (P i)) ∧ iSup P = ⊤ := by
    rw [hc]
    exact ⟨O,aff,cov⟩
  obtain ⟨P,fp,cp⟩ := cover
  have tb : LocallyOfFiniteType c.family.t := by
    rw [hc]; exact inferInstanceAs (LocallyOfFiniteType a.family.t)
  have pb : LocallyOfFiniteType c.family.π := by
    rw [hc]; exact inferInstanceAs (LocallyOfFiniteType (j ≫ a.family.π))
  have ab : IsAffine c.family.B := by
    rw [hc]; exact inferInstanceAs (IsAffine a.family.B)
  have db : topologicalKrullDim c.family.B ≤ D := by
    rw [hc]; exact dim
  obtain ⟨m,tree,_⟩ := atlasOpenStepTrees c db gc all P fp cp
    (fun b r d => piece b (r.trans hr) (d.trans hd))
  exact ⟨m,tree⟩
theorem atlasIntegralTrees {k : Type} [Field k] (a : Ranked k) [NoetherianSpace a.family.X]
    [LocallyOfFiniteType a.family.t] [LocallyOfFiniteType a.family.π] [IsAffine a.family.B]
    {D : ℕ} (dim : topologicalKrullDim a.family.B ≤ D)
    (good : a.family.FibreAt ℂ)
    {ι κ : Type} [Finite ι] [Finite κ]
    (U : ι → a.family.X.Opens) (Z : ι → Closeds a.family.X)
    (V : κ → a.family.B.Opens) (W : κ → Closeds a.family.B)
    (total : ∀ x : a.family.X, x ∈ a.family.total ↔ ∃ i, x ∈ U i ∧ x ∈ Z i)
    (base : ∀ b : a.family.B, b ∈ a.family.base ↔ ∃ i, b ∈ V i ∧ b ∈ W i)
    (hd : D < a.d)
    (ih : ∀ c : Smaller rank a, c.val.family.FibreAt ℂ → ∃ m, Tree c.val m)
    (step : ∀ b : Ranked k, b.r = a.r → b.d = a.d →
      IsIntegral b.family.B → IsIntegral b.family.X → IsAffine b.family.X →
      IsDominant b.family.π → LocallyOfFiniteType b.family.t → LocallyOfFiniteType b.family.π →
      topologicalKrullDim b.family.B ≤ D → (∀ z, topologicalKrullDim ↥(b.family.π ⁻¹' {z}) < b.r) →
      IsAffine b.family.B → ∀ h : ComplexPromised b, ComplexPromisedStep ⟨b,h⟩) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  apply atlasStepTrees a dim good U Z V W total base
  intro b br bd ab tb pb db ax fb gb
  have nb : IsLocallyNoetherian b.family.B := LocallyOfFiniteType.isLocallyNoetherian b.family.t
  have nx : IsLocallyNoetherian b.family.X := LocallyOfFiniteType.isLocallyNoetherian b.family.π
  have ihb : ∀ c : Smaller rank b, c.val.family.FibreAt ℂ → ∃ m, Tree c.val m := by
    intro c hc
    have h := c.property
    change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (b.r,b.d) at h
    rw [br,bd] at h
    exact ih ⟨c.val,h⟩ hc
  have ns : NoetherianSpace b.family.B := by
    have noeth : AlgebraicGeometry.IsNoetherian b.family.B := by
      constructor
    infer_instance
  obtain ⟨m,t,_⟩ := atlasIntegralStep b fb (hd.trans_eq bd.symm) db gb ihb
    (fun c hr hc ib ix af dom tc pc dc fc ac =>
      step c (hr.trans br) (hc.trans bd) ib ix af dom tc pc dc fc (ac ab))
  exact ⟨m,t⟩
#print axioms atlasIntegralTrees
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
