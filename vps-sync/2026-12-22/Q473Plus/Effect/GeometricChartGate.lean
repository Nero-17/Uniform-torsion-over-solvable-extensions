import Q473Plus.Effect.GeometricRadical
import Q473Plus.Effect.SmoothChartGate
import Q473Plus.Effect.PrimeChartQuery
import Q473Plus.Effect.PrimeDescent
import Q473Plus.Effect.LiveIndices

namespace Q473Plus.Effect.Payload
open Atlas Atlas.Query MvPolynomial
variable {K Ω : Type} [Field K] [DecidableEq K] [Encodable K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {n : ℕ} (solve : Query K Empty → Bool)

def geometricChartGate (E : List (Formula K (Fin n))) (w : ℕ) : Bool :=
  smoothChartGate E w && solve (chartPrimeQuery 1 E)

def geometricAtlasGate (E : Fin n → List (Formula K (Fin n))) (c : ℕ) : Bool :=
  match Encodable.decode (α := Fin n → ℕ) c with
  | none => false
  | Option.some w => decide ((liveIndices E).Nonempty ∧
      ∀ i ∈ liveIndices E, geometricChartGate solve (E i) (w i) = true)

noncomputable def chartIdealOver (Ω : Type) [Field Ω] [Algebra K Ω]
    (E : List (Formula K (Fin n))) : Ideal (MvPolynomial (Fin n) Ω) :=
  Ideal.span (Set.range fun j : Fin E.length => (E.get j).poly (algebraMap K Ω))

variable (ref : SimmonsTowsner Ω)
  (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))
include ref correct in
theorem geometricChartGate_iff (hn : 0 < n) (E : List (Formula K (Fin n))) :
    (∃ w, geometricChartGate solve E w = true) ↔
      ValidJacobianInput E ∧ (chartIdealOver Ω E).IsPrime := by
  simp only [geometricChartGate,Bool.and_eq_true,correct,exists_and_right,smoothChartGate_iff]
  constructor
  · rintro ⟨sm,h⟩
    have prime := (chartPrimeQuery_field ref hn E (geometric_radical (Ω := Ω) E sm)).mp h
    exact ⟨(validJacobianInput_iff_quotient E).mpr ⟨prime_descent (Ω := Ω) E prime,sm⟩,prime⟩
  · rintro ⟨ok,prime⟩
    have sm := ((validJacobianInput_iff_quotient E).mp ok).2
    exact ⟨sm,(chartPrimeQuery_field ref hn E (geometric_radical (Ω := Ω) E sm)).mpr prime⟩

include ref correct in
theorem geometricAtlasGate_iff (E : Fin n → List (Formula K (Fin n))) :
    (∃ c, geometricAtlasGate solve E c = true) ↔
      (liveIndices E).Nonempty ∧
      ∀ i ∈ liveIndices E, ValidJacobianInput (E i) ∧ (chartIdealOver Ω (E i)).IsPrime := by
  constructor
  · rintro ⟨c,h⟩
    unfold geometricAtlasGate at h
    cases e : Encodable.decode (α := Fin n → ℕ) c with
    | none => simp [e] at h
    | some w =>
      simp only [e,decide_eq_true_eq] at h
      exact ⟨h.1,fun i hi =>
        (geometricChartGate_iff solve ref correct (Nat.zero_lt_of_lt i.isLt) _).mp ⟨w i,h.2 i hi⟩⟩
  · rintro ⟨live,h⟩
    have hit (i : Fin n) : ∃ w, i ∈ liveIndices E → geometricChartGate solve (E i) w = true := by
      by_cases hi : i ∈ liveIndices E
      · obtain ⟨w,hw⟩ := (geometricChartGate_iff solve ref correct
          (Nat.zero_lt_of_lt i.isLt) _).mpr (h i hi)
        exact ⟨w,fun _ => hw⟩
      exact ⟨0,fun hh => (hi hh).elim⟩
    choose w hw using hit
    refine ⟨Encodable.encode w,?_⟩
    simp only [geometricAtlasGate,Encodable.encodek,decide_eq_true_eq]
    exact ⟨live,hw⟩
end Q473Plus.Effect.Payload
