import CommonLinkedFieldCount
namespace Q473Plus.Effect.FiniteProof
open Payload Extend19 Leaf19 Degree SearchProgramRoot Payload.GeometricFamily
variable {I : Type} [DecidableEq I] (J : I → Type) (D : ℕ)
  {x : WidthKey I D}

theorem cellLayer (qs : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (a v : wideTables J x) (hv : v ∈ wideCells J D (x := x) qs a) : v.1 = a.1 := by
  induction qs generalizing a with
  | nil => simp [wideCells] at hv; exact congrArg Prod.fst hv
  | cons q qs ih =>
    rw [wideCells,List.mem_append] at hv
    rcases hv with h | h
    · exact ih (a.1,q::a.2.1,a.2.2) h
    · exact ih (a.1,a.2.1,q::a.2.2) h

abbrev CutPlan := Σ a : wideNode J D, List (EquationCode (baseIndex a.1 ⊕ pointIndex J a.1))

def plannedCells (plans : List (CutPlan J D)) : List (wideNode J D) :=
  plans.flatMap fun p => (wideCells J D (x := p.1.1) p.2 p.1.2).map (Sigma.mk p.1.1)

theorem plannedMember (plans : ℕ → List (CutPlan J D)) (a v : wideTables J x)
    (qs : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (ha : (⟨⟨x,a⟩,qs⟩ : CutPlan J D) ∈ plans a.1)
    (hv : v ∈ wideCells J D (x := x) qs a) :
    (⟨x,v⟩ : wideNode J D) ∈ plannedCells J D (plans v.1) := by
  rw [cellLayer J D qs a v hv]
  exact List.mem_flatMap.mpr ⟨⟨⟨x,a⟩,qs⟩,ha,List.mem_map.mpr ⟨v,hv,rfl⟩⟩
#print axioms plannedMember
end Q473Plus.Effect.FiniteProof
