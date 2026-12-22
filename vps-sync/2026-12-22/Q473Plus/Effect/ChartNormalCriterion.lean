import Q473Plus.Effect.ChartNormal

namespace Q473Plus.Effect.Atlas.Query
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I] {q : ℕ}

theorem chart_normal_criterion (code : (Fin q → I) → ℕ)
    (D : Submodule K (I → K)) (v : I → I → K) :
    chartNormal code D v ↔
      (∀ i, Pi.single i 1 - v i ∈ D) ∧
      ∃ pick : Fin q → I,
        LinearIndependent K (fun j => D.mkQ (Pi.single (pick j) 1)) ∧
        (∀ u : Fin q → I, LinearIndependent K (fun j => D.mkQ (Pi.single (u j) 1)) →
          code pick ≤ code u) ∧
        ∃ a : I → Fin q → K, ∀ i, v i = ∑ j, a i j • Pi.single (pick j) 1 := by
  have mem (i : I) : Pi.single i 1 - v i ∈ D ↔
      D.mkQ (v i) = D.mkQ (Pi.single i 1) := by
    calc
      _ ↔ Pi.single i 1 - v i ∈ LinearMap.ker D.mkQ := by rw [Submodule.ker_mkQ]
      _ ↔ _ := by rw [LinearMap.mem_ker, map_sub, sub_eq_zero, eq_comm]
  constructor
  · rintro ⟨pick,a,hi,least,ha,hv⟩
    refine ⟨?_,pick,hi,least,a,hv⟩
    intro i
    apply (mem i).mpr
    rw [hv i, map_sum]
    simp only [map_smul]
    exact ha i
  · rintro ⟨hd,pick,hi,least,a,hv⟩
    refine ⟨pick,a,hi,least,?_,hv⟩
    intro i
    have h := (mem i).mp (hd i)
    rw [hv i, map_sum] at h
    simpa only [map_smul] using h

end Q473Plus.Effect.Atlas.Query

