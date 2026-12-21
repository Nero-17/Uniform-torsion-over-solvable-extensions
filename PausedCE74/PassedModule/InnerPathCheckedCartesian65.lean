import InnerPathIndexedCartesian65
import CheckedProjection66

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Extend19 Atlas
open Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 5200

theorem innerPathCheckedCartesian65 {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {l : ℕ} [NumberField (F l)] [DecidableEq (F l)] [Encodable (F l)]
    {Ω : Type} [Field Ω] [Algebra (F l) Ω] [IsAlgClosed Ω]
    {a : Ranked (F l)} {n : ℕ} (C : SeedAtlas a n)
    (machine : Nat.Partrec.Code) (solver : Input × ℤ →. Cut)
    (impl : Implements machine solver) (generate : ℕ → Option RawRequest)
    (safe : ∀ v req, generate v = some req → planValid C Ω solver req)
    (k : ℕ) (q : Query (F l) (Fin C.m))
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
      CheckedProjection66 fs.length (Strat23Support.tableFamily J F cs f N b).occurs
        (fun j => (Strat23Support.tableFamily J F cs f N (fs[j]?.getD b)).occurs) a.family := by
  obtain ⟨i,test,val,top,_⟩ := innerPathCheckedSeed62 C machine solver impl generate safe k q ok
  obtain ⟨b,fs,len,first,child⟩ := make i test val top
  subst n
  exact ⟨b,fs,rfl,CheckedProjection66.mk a C machine solver impl generate safe k q ok i top
    (innerPathIndexedCartesian65 J F cs f N b fs (seedStage a fs.length C.D C.chart C.x i)
      first child)⟩

#print axioms innerPathCheckedCartesian65
end Q473Plus.Effect.FiniteProof
