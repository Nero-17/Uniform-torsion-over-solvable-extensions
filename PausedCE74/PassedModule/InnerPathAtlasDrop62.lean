import CommonStageTableDrops

namespace Q473Plus.Effect.FiniteProof
open Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
open Payload.GeometricFamily.Ranked.ChildTags Strat22 Extend19
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem innerPathAtlasDrop62 {I K : Type} [Field K] (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    (b : wideNode J D) (fs : List (wideNode J D)) (limit : ℕ × ℕ)
    {a : Ranked K} (s : Stage a fs.length) (h : s.Valid)
    (ar : a.r ≤ limit.1) (ad : a.d ≤ limit.2)
    (base : ChartBound (Strat23Support.tableFamily J F cs f N b)
      (s.realizedBranch h none).val.rank)
    (child : ∀ j : Fin fs.length, ChartBound
      (Strat23Support.tableFamily J F cs f N (fs.get j))
      (s.realizedBranch h (some j)).val.rank) :
    ∀ w ∈ b :: fs, Good (Strat23Support.tableFamily J F cs f N w) ∧
      Prod.Lex (· < ·) (· < ·) (size (Strat23Support.tableFamily J F cs f N w)) limit := by
  obtain ⟨eqr,bd,fd⟩ := s.separateDrops h
  intro w hw
  rcases List.mem_cons.mp hw with he | mem
  · subst w
    obtain ⟨good,r,d⟩ := base.minimal
    refine ⟨good,?_⟩
    have rle := r.trans (eqr.le.trans ar)
    have dlt := lt_of_le_of_lt d (lt_of_lt_of_le bd ad)
    rcases lt_or_eq_of_le rle with lt | eq
    · exact Prod.Lex.left _ _ lt
    · generalize hs : size (Strat23Support.tableFamily J F cs f N b) = pair at eq dlt ⊢
      cases pair with
      | mk r₀ d₀ =>
        change r₀ = limit.1 at eq
        subst r₀
        exact Prod.Lex.right _ dlt
  · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    obtain ⟨good,r,_⟩ := (child j).minimal
    exact ⟨good,Prod.Lex.left _ _ (lt_of_le_of_lt r (lt_of_lt_of_le (fd j) ar))⟩

#print axioms innerPathAtlasDrop62
end Q473Plus.Effect.FiniteProof
