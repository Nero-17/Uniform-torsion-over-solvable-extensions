import AtlasBaseOpen
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
variable {k : Type} [Field k]

theorem atlasBranchLocal {a : Ranked k} (ha : AtlasLocal a)
    (U : a.family.X.Opens) (V : a.family.B.Opens) (le : U ≤ a.family.π ⁻¹ᵁ V)
    {T : Scheme.{0}} [CompactSpace T] (q : U.toScheme ⟶ T) (r : T ⟶ V.toScheme)
    (eq : q ≫ r = a.family.π.resLE V U le)
    [LocallyOfFiniteType q] (ft : LocallyOfFiniteType (r ≫ V.ι ≫ a.family.t))
    (dim : topologicalKrullDim T < a.d)
    (fib : ∀ z, topologicalKrullDim ↥(a.family.π ⁻¹' {z}) < a.r) :
    ∃ b : Ranked k, b.family = (a.family.openImage U V le).overBranches q r ∧
      b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b := by
  have := ha.t
  have := ha.π
  have := ha.compact
  have nb : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  have nx : IsLocallyNoetherian a.family.X := LocallyOfFiniteType.isLocallyNoetherian a.family.π
  have ns : AlgebraicGeometry.IsNoetherian a.family.X := by constructor
  let G := (a.family.openImage U V le).overBranches q r
  have db : topologicalKrullDim ↥G.base < a.d :=
    lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) dim
  have whole (z : T) : topologicalKrullDim ↥(q ⁻¹' {z}) < a.r := by
    let l : ↥(q ⁻¹' {z}) → ↥(a.family.π ⁻¹' {V.ι (r z)}) := fun x =>
      ⟨U.ι x.val,by
        change (U.ι ≫ a.family.π) x.val = V.ι (r z)
        have comm : U.ι ≫ a.family.π = (q ≫ r) ≫ V.ι := by
          rw [eq,Scheme.Hom.resLE_comp_ι]
        rw [comm]
        exact congrArg (fun y : T => V.ι (r y)) (show q x.val = z from x.property)⟩
    have emb : Topology.IsInducing l := by
      apply Topology.IsInducing.subtypeVal.of_comp_iff.mp
      exact U.ι.isEmbedding.isInducing.comp Topology.IsInducing.subtypeVal
    exact lt_of_le_of_lt emb.topologicalKrullDim_le (fib _)
  let b : Ranked k := ⟨G,a.r,a.d,db,fun z _ => lt_of_le_of_lt
    (topologicalKrullDim_subspace_le _ _) (whole z)⟩
  have good : G.FibreAt ℂ := (ha.good.openImage U V le).branches q r eq
  have cx : CompactSpace G.X := U.ι.isEmbedding.toHomeomorph.symm.compactSpace
  have base : AtlasFiniteSet (X:=G.B) G.base := by
    refine ⟨Unit,inferInstance,fun _ => ⊤,fun _ => ⊤,?_⟩
    intro x
    exact ⟨fun _ => ⟨(),trivial,trivial⟩,fun _ => Set.mem_univ _⟩
  exact ⟨b,rfl,rfl,rfl,good,ft,inferInstanceAs (LocallyOfFiniteType q),cx,
    inferInstanceAs (CompactSpace T),base,ha.total.pull U.ι,
    lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) dim⟩
#print axioms atlasBranchLocal
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
