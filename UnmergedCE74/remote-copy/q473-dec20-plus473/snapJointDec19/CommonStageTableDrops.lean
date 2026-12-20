import CommonSeparateDrops
import AtlasStrat23Support
namespace Q473Plus.Effect.FiniteProof
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Strat22
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}
set_option maxHeartbeats 2000000

def ChartBound (G : GeometricFamily K) (p : ℕ × ℕ) : Prop :=
  ∃ b : Ranked K, b.family = G ∧ AtlasLocal b ∧ b.r ≤ p.1 ∧ b.d ≤ p.2

theorem ChartBound.minimal {G : GeometricFamily K} {p : ℕ × ℕ}
    (h : ChartBound G p) : Good G ∧ (size G).1 ≤ p.1 ∧ (size G).2 ≤ p.2 := by
  obtain ⟨b,hb,t,r,d⟩ := h
  obtain ⟨i,j⟩ := least b hb t
  exact ⟨⟨b,hb,t⟩,i.trans r,j.trans d⟩

theorem stageTableDrops (s : Stage a n) (h : s.Valid) {L : Type} [Field L]
    (G : GeometricFamily L) (p : ℕ × ℕ)
    (aR : a.r ≤ p.1) (aD : a.d ≤ p.2)
    (base : ChartBound G (s.realizedBranch h none).val.rank)
    {Y : Type} (H : Y → GeometricFamily L) (fs : List Y)
    (lift : ∀ y ∈ fs, ∃ i : Fin n, ChartBound (H y) (s.realizedBranch h (some i)).val.rank) :
    Good G ∧ (size G).1 ≤ p.1 ∧ (size G).2 < p.2 ∧
      ∀ y ∈ fs, Good (H y) ∧ (size (H y)).1 < p.1 := by
  obtain ⟨eq,bd,fd⟩ := s.separateDrops h
  obtain ⟨g,x,y⟩ := base.minimal
  refine ⟨g,x.trans (eq.le.trans aR),lt_of_le_of_lt y (lt_of_lt_of_le bd aD),?_⟩
  intro v hv
  obtain ⟨i,hi⟩ := lift v hv
  obtain ⟨f,u,_⟩ := hi.minimal
  exact ⟨f,lt_of_le_of_lt u (lt_of_lt_of_le (fd i) aR)⟩
#print axioms stageTableDrops
end Q473Plus.Effect.FiniteProof
