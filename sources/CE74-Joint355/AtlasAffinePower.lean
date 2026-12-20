import AtlasOpenCover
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

inductive AtlasPowerMap (a : Ranked k) : Prop where
  | model (n : ℕ)
    {E I : Type} [Field E] [NumberField E] [Fintype I]
    (f : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of k))
    {Y T : Scheme.{0}} [IsIntegral T]
    (j : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of E))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)]
    (empty : emptyLogReference t) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim T = dim)
    (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = dim) :
    AtlasPowerMap a

theorem atlasAffinePower [Encodable k] [DecidableEq k] [Algebra R S] [Algebra.FiniteType R S]
    (comm : (algebraMap S L).comp (algebraMap R S) = (algebraMap K L).comp (algebraMap R K))
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType t]
    (base : Set (Spec (CommRingCat.of R))) (total : Set (Spec (CommRingCat.of S)))
    (a : Ranked k) (n : ℕ) (dim : ringKrullDim (S ⊗[R] K) ≤ n)
    (D : ℕ) (bd : ringKrullDim R ≤ D) (hd₀ : D < a.d) (hn : n < a.r)
    (same : a.family = affineSource (CommRingCat.ofHom (algebraMap R S)) t base total) (ha : ComplexPromised a)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ), d.r = a.r → d.d = a.d →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → AtlasPowerMap d) : ComplexPromisedStep ⟨a,ha⟩ := by
  obtain ⟨d,m,hr,hd,gi,sm,gd,ib,ft,zero,positive⟩ :=
    affine_complex_promised K L comm t base total a n dim D bd hd₀ hn same ha
  by_cases hm : m = 0
  · exact zero hm
  cases model d m hr hd gi sm gd ib ft (Nat.pos_of_ne_zero hm) with
  | model j f u p t compat g empty pos dimension general =>
    obtain ⟨C,_,step⟩ := positive j
    exact step f u p t compat g empty solvers citations pos dimension general ext
#print axioms atlasAffinePower
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
