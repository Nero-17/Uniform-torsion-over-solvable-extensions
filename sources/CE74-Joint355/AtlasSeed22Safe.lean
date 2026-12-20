import CommonRunCut
import AtlasVojta20Global
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas Cardinal
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 4500
variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {solver : Input × ℤ →. Cut}
    [Infinite Ω]
    (root : Ranked K) (A : ∀ a : Ranked K, ∀ n, Option (SeedAtlas a n))
    (D : ℕ → AtlasFieldDisc K Ω solver)
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)
    (compatible : ∀ a : Subtype (generated root (rebuilt A)), ∀ n (C : SeedAtlas a.val n),
      A a.val n = Option.some C → LocallyOfFiniteType (a.val.family.powers.q n ≫ a.val.family.t) ∧
        C.chart ≫ (a.val.family.powers.q n ≫ a.val.family.t) =
          Spec.map (CommRingCat.ofHom (algebraMap K C.R)))

theorem rebuiltDiscPlanSafe22 (a : Subtype (generated root (rebuilt A))) {n : ℕ}
    (C : SeedAtlas a.val n) (present : A a.val n = some C) :
    ∀ v req, rebuiltSearchDisc root A solver D ext ref refs large compatible a n C v = some req →
      planValid C Ω solver req := by
  intro v req hv
  letI := (compatible a n C present).1
  unfold rebuiltSearchDisc at hv
  rw [onSeed_eq present] at hv
  obtain ⟨p,_,hp⟩ := Option.bind_eq_some_iff.mp hv
  exact (D p.1).safe C (compatible a n C present).2 ext large ref refs p.2 req hp

theorem sameRunCut22 {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
    (machine : Nat.Partrec.Code) (impl : Implements machine solver)
    (generate : ℕ → Option RawRequest)
    (safe : ∀ v req, generate v = some req → planValid C Ω solver req)
    (k : ℕ) (q : Query K (Fin C.m))
    (hk : runCandidate machine (planInput generate) (compilePlan C generate) k = some q) :
    runCut C machine generate k = some ⟨C.m,.both (patchBase C.E) q⟩ ∧
    validPlanQuery C Ω q ∧
    ∀ j r p, runCut C machine generate j = some ⟨r,p⟩ →
      ∀ x : Fin r → K, ¬ Atlas.Query.holds id p (algebraMap K (AlgebraicClosure K) ∘ x) := by
  refine ⟨by rw [runCut,hk]; rfl,?_,runCut_safe C machine solver impl generate safe⟩
  obtain ⟨v,b,out,hb,ho,hq⟩ := (planCandidate_exact C machine solver impl generate q).mp ⟨k,hk⟩
  obtain ⟨q',hq',good⟩ := (safe v b hb).2 out ho
  have eq := Option.some.inj (hq'.symm.trans hq)
  exact eq ▸ good

#print axioms rebuiltDiscPlanSafe22
#print axioms sameRunCut22
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

