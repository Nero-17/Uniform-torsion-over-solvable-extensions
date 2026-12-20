import CommonPreparedCap
namespace Q473Plus.Effect.FiniteProof.Extend19
variable {I : Type} (J : I → Type) (D : ℕ)
    (F : ℕ → Type) [∀ n, Field (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1))
    (tables : ∀ n, (ℕ → F n) → List (wideNode J D))

def widthNeeded (n : ℕ) (c : ℕ → F n) : ℕ :=
  ((tables n c).map fun a => supportBound (a.2.2.1 ++ a.2.2.2)).foldr max 0

def reserve := preparedCap F cs f (widthNeeded J D F tables)

theorem reserved {x : WidthKey I D} (a : wideTables J x)
    (ha : (⟨x,a⟩ : wideNode J D) ∈ tables a.1 (layerCoeff F cs f (reserve J D F cs f tables) a.1))
    (i : ℕ) : supportBound (a.2.1 ++ a.2.2) ≤ reserve J D F cs f tables (a.1+i) := by
  refine le_trans ?_ (preparedFits F cs f (widthNeeded J D F tables) a.1 i)
  unfold widthNeeded
  have aux (l : List (wideNode J D)) (mem : (⟨x,a⟩ : wideNode J D) ∈ l) :
      supportBound (a.2.1 ++ a.2.2) ≤
        (l.map fun b => supportBound (b.2.2.1 ++ b.2.2.2)).foldr max 0 := by
    induction l with
    | nil => simp at mem
    | cons b bs ih =>
      rcases List.mem_cons.mp mem with eq | rest
      · subst b
        exact le_max_left _ _
      · exact le_trans (ih rest) (le_max_right _ _)
  exact aux _ ha
#print axioms reserved
end Q473Plus.Effect.FiniteProof.Extend19
