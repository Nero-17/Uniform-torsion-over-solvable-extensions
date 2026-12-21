import Q473StrataReducedRetainedDropNative28
import Q473StrataGenericHitNative30
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false

theorem reducedRetainedCoverNative30 {k : Type} [Field k] (a : Ranked k) (ha : AtlasLocal a)
    [IsIntegral a.family.B] [PerfectField a.family.B.functionField]
    [AlgebraicGeometry.IsReduced a.family.X]
    (parent : a.family.B.Opens) (mem : genericPoint a.family.B ∈ parent) (d : ℕ) (zero : d.pred = 0) :
    let Y := pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))
    let f := pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))
    topologicalKrullDim ↥Y < d →
    ∃ (V : {C : ↥(irreducibleComponents ↥(pullback a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)))) //
      ¬ topologicalKrullDim ↥C.val < d.pred} → a.family.X.Opens) (W : a.family.B.Opens),
      genericPoint a.family.B ∈ W ∧ W ≤ parent ∧ (∀ i, Smooth ((V i).ι ≫ a.family.π)) ∧
      (∀ i, pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)) i.val.property.1.genericPoint ∈
        ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))) ∧
      (∀ i, (pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B))) ⁻¹'
        ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B)) ⊆ i.val.val) ∧
      (∀ i j, i ≠ j → Disjoint ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))
        ((V j : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))) ∧
      ∀ x : a.family.X, a.family.π x ∈ W → ∃ i, x ∈ V i := by
  intro Y f bound
  haveI := ha.t
  haveI := ha.π
  haveI := ha.compact
  haveI := ha.compactBase
  haveI : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  haveI : IsLocallyNoetherian a.family.X := LocallyOfFiniteType.isLocallyNoetherian a.family.π
  haveI : AlgebraicGeometry.IsNoetherian a.family.X := by constructor
  haveI : AlgebraicGeometry.IsNoetherian a.family.B := by constructor
  obtain ⟨V,W,hw,sub,sm,live,inside,disj,op,drop,avoid⟩ :=
    reducedRetainedDropNative28 a ha parent mem d bound
  let U : Set a.family.X := ⋃ i, ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))
  have uop : IsOpen U := isOpen_iUnion fun i =>
    (V i).isOpen.inter (W.isOpen.preimage a.family.π.continuous)
  have hit : ∀ y : Y, f y ∈ U := by
    intro y
    by_contra hn
    let R : Set Y := ⋃ i, f ⁻¹' ((V i : Set a.family.X) ∩ a.family.π ⁻¹' (W : Set a.family.B))
    have hy : y ∉ R := fun h => hn (by
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact Set.mem_iUnion.mpr ⟨i,hi⟩)
    let z : ↥(Rᶜ : Set Y) := ⟨y,hy⟩
    letI : Nonempty (IrreducibleCloseds ↥(Rᶜ : Set Y)) :=
      ⟨⟨closure ({z} : Set ↥(Rᶜ : Set Y)),isIrreducible_singleton.closure,isClosed_closure⟩⟩
    have hdim : topologicalKrullDim ↥(Rᶜ : Set Y) < d.pred := drop
    rw [zero] at hdim
    have nonneg : 0 ≤ topologicalKrullDim ↥(Rᶜ : Set Y) := by
      unfold topologicalKrullDim
      exact Order.krullDim_nonneg
    exact (not_lt_of_ge nonneg) (by simpa using hdim)
  obtain ⟨W',hw',le,cover⟩ := genericCoverNative30 a.family.π W hw U uop hit
  refine ⟨V,W',hw',le.trans sub,sm,?_,?_,?_,?_⟩
  · intro i
    refine ⟨(live i).1,?_⟩
    change a.family.π (pullback.fst a.family.π (a.family.B.fromSpecStalk (genericPoint a.family.B)) i.val.property.1.genericPoint) ∈ W'
    rw [genericPullbackPoint]
    exact hw'
  · intro i y hy
    exact inside i ⟨hy.1,le hy.2⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact Set.disjoint_left.mp (disj i j ne) ⟨hxi.1,le hxi.2⟩ ⟨hxj.1,le hxj.2⟩
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cover x hx)
    exact ⟨i,hi.1⟩

#print axioms reducedRetainedCoverNative30
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
