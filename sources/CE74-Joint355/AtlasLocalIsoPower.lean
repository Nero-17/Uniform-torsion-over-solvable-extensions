import AtlasLocalTransport
import AtlasLocalPower
import AtlasAffineTransport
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

theorem atlasLocalIsoPower [Encodable k] [DecidableEq k] [Algebra R S] [Algebra.FiniteType R S]
    (comm : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (a : Ranked k) (ha : AtlasLocal a)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ m, Tree c.val m)
    (whole : ∀ z, topologicalKrullDim ↥(a.family.π ⁻¹' {z}) < a.r)
    (e : a.family.X ≅ Spec (CommRingCat.of S)) (u : a.family.B ≅ Spec (CommRingCat.of R))
    (sq : e.inv ≫ a.family.π = Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ u.inv)
    [LocallyOfFiniteType a.family.t]
    (n : ℕ) (dim : ringKrullDim (S ⊗[R] K) ≤ n)
    (D : ℕ) (bd : ringKrullDim R ≤ D) (hd₀ : D < a.d) (hn : n < a.r)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ), d.r = a.r → d.d = a.d →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → AtlasPowerMap d) : ∃ m, Tree a m := by
  apply atlasLocalTransport a ha whole (CommRingCat.ofHom (algebraMap R S)) e u sq
  intro b hb hr hd gb fb
  have ihb : ∀ c : Smaller rank b, AtlasLocal c.val → ∃ m, Tree c.val m := by
    intro c hc
    have h := c.property
    change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (b.r,b.d) at h
    rw [hr,hd] at h
    exact ih ⟨c.val,h⟩ hc
  apply atlasLocalPower K L comm (u.inv ≫ a.family.t) _ _ b n dim D bd
    (hd₀.trans_eq hd.symm) (hn.trans_eq hr.symm) hb gb fb ihb solvers citations ext
  intro d m r s
  exact model d m (r.trans hr) (s.trans hd)
#print axioms atlasLocalIsoPower
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

