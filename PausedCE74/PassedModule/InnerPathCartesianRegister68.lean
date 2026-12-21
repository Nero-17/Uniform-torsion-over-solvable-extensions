import InnerPathCheckedCartesian65
import InnerPathRegister68

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Extend19 Atlas
open Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 5200

theorem innerPathCartesianRegister68 {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    [∀ l, NumberField (F l)] [∀ l, DecidableEq (F l)] [∀ l, Encodable (F l)]
    [DecidableEq (wideNode J D)]
    (rows : List (wideNode J D × wideNode J D × List (wideNode J D)))
    (valid : ∀ a b fs, (a,b,fs) ∈ rows → ProjectionRow68 J F cs f N a b fs)
    (w : wideNode J D)
    {Ω : Type} [Field Ω] [Algebra (F w.2.1) Ω] [IsAlgClosed Ω]
    {a : Ranked (F w.2.1)} {n : ℕ} (same : a.family = Strat23Support.tableFamily J F cs f N w) (C : SeedAtlas a n)
    (machine : Nat.Partrec.Code) (solver : Input × ℤ →. Cut)
    (impl : Implements machine solver) (generate : ℕ → Option RawRequest)
    (safe : ∀ v req, generate v = some req → planValid C Ω solver req)
    (k : ℕ) (q : Query (F w.2.1) (Fin C.m))
    (ok : runCandidate machine (planInput generate) (compilePlan C generate) k = some q)
    (make : ∀ i, seedValid C.x C.E C.rel i = true →
      let s := seedStage a n C.D C.chart C.x i
      s.Valid →
      (∀ (y : Fin C.m → Ω) z, chartPoint C y z → z ∈ s.V n → Atlas.Query.holds id q y) →
      ∃ (b : wideNode J D) (fs : List (wideNode J D)), fs.length = n ∧
        InnerPathTableCartesian65 J F cs f N b (a.family.powers.basePart s.V) ∧
        ∀ j : Fin fs.length, InnerPathTableCartesian65 J F cs f N (fs.get j)
          (a.family.powers.fibrePart s.V j.val)) :
    ∃ (b : wideNode J D) (fs : List (wideNode J D)), fs.length = n ∧
      let next := rows ++ [(w,b,fs)]
      projectionLookup68 next w rows.length = some (b,fs) ∧
      (∀ c t, t < rows.length → projectionLookup68 next c t = projectionLookup68 rows c t) ∧
      (∀ c d gs, (c,d,gs) ∈ next → ProjectionRow68 J F cs f N c d gs) ∧
      (∀ c t d gs, projectionLookup68 next c t = some (d,gs) →
        ProjectionRow68 J F cs f N c d gs) := by
  obtain ⟨b,fs,len,cert⟩ := innerPathCheckedCartesian65 J F cs f N C machine solver impl
    generate safe k q ok make
  rw [same] at cert
  exact ⟨b,fs,len,innerPathRegister68 J F cs f N rows valid w b fs cert⟩

#print axioms innerPathCartesianRegister68
end Q473Plus.Effect.FiniteProof
