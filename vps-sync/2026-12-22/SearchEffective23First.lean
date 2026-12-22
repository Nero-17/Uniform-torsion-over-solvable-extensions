import SearchEffective23Min
import SearchEffective23Window
namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Cardinal Project19
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SourceCut.finite
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 5200

def windowTest23 (g : ℕ → Option RawRequest) (_ k : ℕ) : Bool :=
  !(requestWindow g k).isEmpty

theorem windowTest23_iff (g : ℕ → Option RawRequest) (x k : ℕ) :
    windowTest23 g x k = true ↔ ∃ b, b ∈ requestWindow g k := by
  unfold windowTest23
  cases requestWindow g k with
  | nil => simp
  | cons b l => simp

variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Infinite Ω]
    (solver : Input × ℤ →. Cut) (D : AtlasFieldDisc K Ω solver)
    (ext : NormalizedExtension) (large : ℵ₀ < #Ω)
    (ref : Atlas.Query.SimmonsTowsner Ω) (refs : SchemeCitations)

theorem SourceCut.firstWindow23 (s : SourceCut K) (h : D.dominates s.a s.n) :
    let g := D.generate s.C s.base ext large ref refs
    let first := SearchEffective23Min.first (windowTest23 g) 0
    first.Dom ∧ ∀ k ∈ first, (∃ b, b ∈ requestWindow g k ∧ planValid s.C Ω solver b) ∧
      ∀ j < k, ∀ b, b ∉ requestWindow g j := by
  intro g first
  obtain ⟨safe,k,b,hb⟩ := SourceCut.window solver D ext large ref refs s h
  constructor
  · exact (SearchEffective23Min.terminates (windowTest23 g) 0).mpr
      ⟨k,(windowTest23_iff g 0 k).mpr ⟨b,hb k le_rfl⟩⟩
  · intro n hn
    obtain ⟨hit,early⟩ := (SearchEffective23Min.specification (windowTest23 g) 0 n).mp hn
    obtain ⟨u,hu⟩ := (windowTest23_iff g 0 n).mp hit
    refine ⟨⟨u,hu,safe n u hu⟩,?_⟩
    intro j hj v hv
    have bad := (windowTest23_iff g 0 j).mpr ⟨v,hv⟩
    rw [early j hj] at bad
    contradiction

#print axioms SourceCut.firstWindow23
end Q473Plus.Effect.FiniteProof
