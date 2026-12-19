import Q473Plus.Effect.SkewReduction
import Q473Plus.Effect.FourGround
import Q473Plus.Effect.Pack
noncomputable section
namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.Main Q473.ModelBridge Q473Plus.Effect.Coleman
variable {K : Type} [Field K] {A : AbelianVariety K} (B : BinaryProduct A A)
    (P : BinaryProduct B.variety B.variety) (N : ℕ)
    {V : Type} [NormedAddCommGroup V] [Module ℚ V]

def fourDivision (x : ↥(division B.variety.Points N) × ↥(division B.variety.Points N)) :
    Fin 4 → ↥(division A.Points N) :=
  ![(divisionPair B.points N x.1).1,(divisionPair B.points N x.1).2,
    (divisionPair B.points N x.2).1,(divisionPair B.points N x.2).2]

theorem fourReduction_iff (D : AddSubgroup (V × ↥(division A.Points N))) (v : Pairs V)
    (x : ↥(division B.variety.Points N) × ↥(division B.variety.Points N)) :
    ((v.1,x.1) ∈ pairReduction D (divisionPair B.points N) ∧
      (v.2,x.2) ∈ pairReduction D (divisionPair B.points N)) ↔
      ∀ i : Fin 4, (pack v i, fourDivision B N x i) ∈ D := by
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ i
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
  · intro h
    exact ⟨⟨h 0,h 1⟩,⟨h 2,h 3⟩⟩

theorem fourDivision_val (x : ↥(division B.variety.Points N) × ↥(division B.variety.Points N))
    (i : Fin 4) :
    (fourDivision B N x i).val = (fourProj B P i).pts ((divisionPair P.points N).symm x).val := by
  fin_cases i <;> simp [fourDivision, fourProj, B.fst_apply, B.snd_apply, P.fst_apply,
    P.snd_apply, divisionPair]
end Q473Plus.Effect.RankTables
end
