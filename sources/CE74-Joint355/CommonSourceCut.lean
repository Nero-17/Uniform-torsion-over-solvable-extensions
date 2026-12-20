import AtlasSeed22Actual
import CommonConcreteFieldCount
namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Cardinal Project19
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 5200

structure SourceCut (K : Type) [Field K] [NumberField K] [Encodable K] [DecidableEq K] where
  a : Ranked K
  n : ℕ
  C : SeedAtlas a n
  [finite : LocallyOfFiniteType (a.family.powers.q n ≫ a.family.t)]
  base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
    Spec.map (CommRingCat.ofHom (algebraMap K C.R))
attribute [local instance] SourceCut.finite

variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Infinite Ω]
    (solver : Input × ℤ →. Cut) (D : AtlasFieldDisc K Ω solver)
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)

variable (machine : Nat.Partrec.Code)
def SourceCut.result (s : SourceCut K) (k : ℕ) : Option (CutResult K) :=
  runCut s.C machine (D.generate s.C s.base ext large ref refs) k

theorem SourceCut.safe (impl : Implements machine solver) (s : SourceCut K) (k r : ℕ) (q : Query K (Fin r))
    (ok : s.result solver D ext large ref refs machine k = some ⟨r,q⟩)
    (x : Fin r → K) :
    ¬ Atlas.Query.holds id q (algebraMap K (AlgebraicClosure K) ∘ x) := by
  have valid := D.safe s.C s.base ext large ref refs
  exact runCut_safe s.C machine solver impl _ valid k r q ok x
#print axioms SourceCut.safe
end Q473Plus.Effect.FiniteProof
