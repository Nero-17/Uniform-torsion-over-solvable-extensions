import AtlasAffineIsoPower
import AtlasTwoCovers
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open Q473Plus.Effect.RelativeConstants
open IntermediateField CategoryTheory AlgebraicGeometry PrimeSpectrum
open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
  [Algebra.EssFiniteType K L]
variable {R S : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing S] [IsDomain S]
  [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
variable {k : Type} [Field k] {P : Ranked k → Prop}
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 800000


open ChildTags CategoryTheory.Limits
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

theorem atlasAffineFull [Encodable k] [DecidableEq k] [Algebra R S] [Algebra.FiniteType R S]
    (comm : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (a : Ranked k) (ha : ComplexPromised a)
    (e : a.family.X ≅ Spec (CommRingCat.of S)) (u : a.family.B ≅ Spec (CommRingCat.of R))
    (sq : e.inv ≫ a.family.π = Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ u.inv)
    [LocallyOfFiniteType a.family.t]
    (fib : ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r)
    (D : ℕ) (bd : topologicalKrullDim a.family.B ≤ D) (hd₀ : D < a.d) (hr : 0 < a.r)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ), d.r = a.r → d.d = a.d →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → AtlasPowerMap d) : ComplexPromisedStep ⟨a,ha⟩ := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have all (b : Spec (CommRingCat.of R)) : topologicalKrullDim ↥(g ⁻¹' {b}) < a.r := by
    let l : ↥(g ⁻¹' {b}) → ↥(a.family.π ⁻¹' {u.inv b}) := fun x =>
      ⟨e.inv x.val,by
        change (e.inv ≫ a.family.π) x.val = u.inv b
        rw [sq]
        exact congrArg (fun z : Spec (CommRingCat.of R) => u.inv z)
          (show g x.val = b from x.property)⟩
    have emb : Topology.IsInducing l := by
      apply Topology.IsInducing.subtypeVal.of_comp_iff.mp
      exact e.inv.isEmbedding.isInducing.comp Topology.IsInducing.subtypeVal
    exact lt_of_le_of_lt emb.topologicalKrullDim_le (fib _)
  have db : ringKrullDim R ≤ D :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).ge.trans
      (u.inv.isEmbedding.isInducing.topologicalKrullDim_le.trans bd)
  exact atlasAffineIsoPower K L comm a ha e u sq a.r.pred
    (atlasAffineGenericDim (E := K) all) D db hd₀ (Nat.pred_lt hr.ne') solvers citations ext model

#print axioms atlasAffineFull
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem atlasNoetherian {k : Type} [Field k] (a : Ranked k) [NoetherianSpace a.family.X]
    (good : a.family.FibreAt ℂ)
    {ι κ : Type} [Finite ι] [Finite κ]
    (U : ι → a.family.X.Opens) (Z : ι → Closeds a.family.X)
    (V : κ → a.family.B.Opens) (W : κ → Closeds a.family.B)
    (total : ∀ x : a.family.X, x ∈ a.family.total ↔ ∃ i, x ∈ U i ∧ x ∈ Z i)
    (base : ∀ b : a.family.B, b ∈ a.family.base ↔ ∃ i, b ∈ V i ∧ b ∈ W i)
    (piece : ∀ (Y : Scheme.{0}) (j : Y ⟶ a.family.X), IsImmersion j →
      Set.range j ⊆ a.family.total ∩ a.family.π ⁻¹' a.family.base →
      (∀ b, topologicalKrullDim ↥((j ≫ a.family.π) ⁻¹' {b}) < a.r) →
      ∀ c : Ranked k, c.family = ⟨Y,a.family.B,j ≫ a.family.π,a.family.t,
          a.family.base,Set.univ⟩ → c.r = a.r → c.d = a.d → ComplexPromised c →
        ∀ (I : Type) [Finite I] (O : I → Y.Opens), (∀ i, IsAffineOpen (O i)) →
        iSup O = ⊤ → ∃ n, Tree c n) :
    ∃ m, Tree a m ∧ Degree.familyBound a.family m := by
  apply atlasTwoCovers a good U Z V W total base
  intro Y j im active fib c hc hr hd gc
  haveI : CompactSpace Y := j.isEmbedding.toHomeomorph.symm.compactSpace
  let C := Y.affineCover.finiteSubcover
  have aff (i : C.I₀) : IsAffineOpen (C.f i).opensRange := by
    have : IsAffine (C.X i) := by
      unfold C
      erw [Y.affineCover.finiteSubcover_X i]
      apply Scheme.isAffine_affineCover
    exact isAffineOpen_opensRange _
  exact piece Y j im active fib c hc hr hd gc C.I₀ (fun i => (C.f i).opensRange)
    aff C.iSup_opensRange
#print axioms atlasNoetherian
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
