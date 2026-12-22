import Q473Plus.Effect.GeneratedThreshold
namespace Q473Plus.Effect
variable {K S J Ω : Type} [Field K] [Field S] [Algebra K S] [Field Ω] [Algebra K Ω]
    (A : J → Subalgebra K S) (h t : J → Sˣ) {l a : ℕ}
    (H : Fin l → S × (∀ j, A j))

def projectiveCut (C : (Fin a → Fin l) → K) : S × (∀ j, A j) :=
  ∑ w, C w • ∏ i, H (w i)

theorem projectiveCut_mem (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (C : (Fin a → Fin l) → K) : projectiveCut A H C ∈ tupleSpace A h t (a,0) := by
  apply Submodule.sum_mem
  intro w _
  apply Submodule.smul_mem
  simpa using section_product _ (tuple_one A h t) (tuple_mul A h t)
    Finset.univ (fun i => H (w i)) (1,0) (fun _ => hh _)

theorem projectiveCut_value (C : (Fin a → Fin l) → K) (x : ChartPoint A Ω) :
    sectionAtPoint A x (projectiveCut A H C) =
      ∑ w, C w • ∏ i, sectionAtPoint A x (H (w i)) := by
  simp only [projectiveCut,map_sum,map_smul,map_prod]

theorem section_nonempty (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (j : J) [Algebra.FiniteType K (A j)] (d) (s) (hs : s ∈ tupleSpace A h t d)
    (nz : s.1 ≠ 0) : ∃ x : ChartPoint A Ω, sectionAtPoint A x s ≠ 0 := by
  by_contra! bad
  have eq := tuple_faithful A h t (fun z : ChartPoint A Ω => z.1) (fun z => z.2) j
    (fun u hu => affine_separates (K := K) Ω u (fun v => hu ⟨j,v⟩ rfl)) d s hs bad
  exact nz (congrArg Prod.fst eq)

theorem projectiveCut_proper (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (j : J) [Algebra.FiniteType K (A j)] (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (C : (Fin a → Fin l) → K) (nz : ∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) :
    letI := sectionTopology A h t Ω
    let E := {x : ChartPoint A Ω | ∑ w, C w • ∏ i, sectionAtPoint A x (H (w i)) = 0}
    IsClosed E ∧ Eᶜ.Nonempty := by
  letI := sectionTopology A h t Ω
  have mem := projectiveCut_mem A h t H hh C
  have n : (projectiveCut A H C).1 ≠ 0 := by
    change (AlgHom.fst K S (∀ j, A j)) (projectiveCut A H C) ≠ 0
    simp only [projectiveCut,map_sum,map_smul,map_prod]
    exact nz
  obtain ⟨x,hx⟩ := section_nonempty A h t Ω j _ _ mem n
  have cl := zero_closed A h t Ω _ _ mem
  simp_rw [projectiveCut_value] at cl hx
  exact ⟨cl,x,hx⟩
end Q473Plus.Effect
