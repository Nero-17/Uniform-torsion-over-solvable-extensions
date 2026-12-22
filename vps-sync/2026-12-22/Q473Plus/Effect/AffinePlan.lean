import Q473Plus.Effect.AffineCandidate
import Q473Plus.Effect.RequestCandidate
set_option synthInstance.maxSize 3000
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)

abbrev AffinePlan (K : Type) (k : ℕ) :=
  Σ m : ℕ, Σ d : ℕ, List (Formula K (Fin m)) × (Fin k → Formula K (Fin m)) ×
    Formula K (Fin m) × Formula K (Fin m) × (Fin d → Formula K (Fin m))

def renderPlan (p : AffinePlan K C.m) (out : Cut) : Query K (Fin C.m) :=
  affineCandidate C p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 out

variable [Encodable K]
def readPlan (tag : ℕ) (out : Cut) : Option (Query K (Fin C.m)) :=
  (Encodable.decode (α := AffinePlan K C.m) tag).map (fun p => renderPlan C p out)

theorem readPlan_encode (p : AffinePlan K C.m) (out : Cut) :
    readPlan C (Encodable.encode p) out = some (renderPlan C p out) := by
  simp [readPlan]

abbrev RawRequest := RequestTag ℕ

def planInput (generate : ℕ → Option RawRequest) (tag : ℕ) : Option (Input × ℤ) :=
  (generate tag).map requestPayload

def compilePlan (generate : ℕ → Option RawRequest) (tag : ℕ) (out : Cut) :
    Option (Query K (Fin C.m)) :=
  (generate tag).bind fun b => readPlan C b.1 out

theorem planCandidate_exact (machine : Nat.Partrec.Code) (solver : Input × ℤ →. Cut)
    (impl : Implements machine solver) (generate : ℕ → Option RawRequest) (q : Query K (Fin C.m)) :
    (∃ k, runCandidate machine (planInput generate) (compilePlan C generate) k = some q) ↔
      ∃ tag b out, generate tag = some b ∧ out ∈ solver (requestPayload b) ∧
       readPlan C b.1 out = some q := by
  rw [runCandidate_exact machine solver impl]
  constructor
  · rintro ⟨tag,x,out,hx,hm,ho⟩
    cases hg : generate tag with
    | none => simp [planInput,hg] at hx
    | some b =>
      have e : requestPayload b = x := by simpa [planInput,hg] using hx
      exact ⟨tag,b,out,hg,e.symm ▸ hm,by simpa [compilePlan,hg] using ho⟩
  · rintro ⟨tag,b,out,hg,hm,hq⟩
    exact ⟨tag,_,out,by simp [planInput,hg],hm,by simpa [compilePlan,hg] using hq⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
