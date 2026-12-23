import Q473Plus.Effect.LefschetzQuery
import Mathlib

namespace Q473.Lefschetz2032
open Module

variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Select whole images. The same finite family works for every vector. -/
theorem selectImages (A : I → Submodule K V) (N : ℕ) (hdim : finrank K V ≤ N) :
    ∃ s : Finset I, s.card ≤ N ∧ (⨆ i ∈ s, A i) = ⨆ i, A i := by
  classical
  let U : Finset I → Submodule K V := fun s => ⨆ i ∈ s, A i
  suffices aux : ∀ m : ℕ, ∀ s : Finset I, s.card ≤ finrank K (U s) →
      N ≤ finrank K (U s) + m →
      ∃ t : Finset I, t.card ≤ N ∧ U t = ⨆ i, A i by
    exact aux N ∅ (by simp) (by omega)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s hs hm
    have bound : ∀ t, finrank K (U t) ≤ N :=
      fun t => (U t).finrank_le.trans hdim
    by_cases hall : ∀ i, A i ≤ U s
    · exact ⟨s, hs.trans (bound s), le_antisymm
        (iSup_le fun i => iSup_le fun _ => le_iSup A i) (iSup_le hall)⟩
    push_neg at hall
    obtain ⟨i, hi⟩ := hall
    have hi' : A i ≤ U (insert i s) :=
      le_iSup_of_le i (le_iSup_of_le (Finset.mem_insert_self i s) le_rfl)
    have grow : U s < U (insert i s) := by
      refine lt_of_le_not_ge ?_ (fun e => hi (hi'.trans e))
      exact iSup_le fun j => iSup_le fun hj =>
        le_iSup_of_le j (le_iSup_of_le (Finset.mem_insert_of_mem hj) le_rfl)
    have inc := Submodule.finrank_lt_finrank_of_lt grow
    have top := bound (insert i s)
    have card := Finset.card_insert_le i s
    exact ih (m - 1) (by omega) (insert i s) (by omega) (by omega)

/-- Bounded formulation of equality with the derived subspace. -/
def bounded (A : I → Submodule K V) (D : Submodule K V) (N : ℕ) : Prop :=
  (∀ i, A i ≤ D) ∧ ∃ s : Finset I, s.card ≤ N ∧ D ≤ ⨆ i ∈ s, A i

theorem bounded_iff (A : I → Submodule K V) (D : Submodule K V)
    (N : ℕ) (hdim : finrank K V ≤ N) :
    bounded A D N ↔ D = ⨆ i, A i := by
  constructor
  · rintro ⟨ha, s, _, hs⟩
    exact le_antisymm (hs.trans (iSup_le fun i => iSup_le fun _ => le_iSup A i))
      (iSup_le ha)
  · intro e
    obtain ⟨s, hc, he⟩ := selectImages A N hdim
    subst D
    exact ⟨fun i => le_iSup A i, s, hc, he.ge⟩

/-- The two interpretations must use one and the same sentence. -/
theorem transfer {W J S : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (N : ℕ) (hc : finrank ℂ W ≤ N) (hk : finrank K V ≤ N)
    (B : J → Submodule ℂ W) (E : Submodule ℂ W)
    (A : I → Submodule K V) (D : Submodule K V)
    (modelsC modelsK : S → Prop) (φ : S)
    (encode : bounded B E N → modelsC φ)
    (decode : modelsK φ → bounded A D N)
    (lefschetz : ∀ ψ, modelsC ψ → modelsK ψ)
    (complex_case : E = ⨆ j, B j) : D = ⨆ i, A i :=
  (bounded_iff A D N hk).mp
    (decode (lefschetz φ (encode ((bounded_iff B E N hc).mpr complex_case))))

open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query

/-- Specialization to a closed rational query using the project transfer theorem. -/
theorem transferQuery [CharZero K] [IsAlgClosed K]
    {W J : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (N : ℕ) (hc : finrank ℂ W ≤ N) (hk : finrank K V ≤ N)
    (B : J → Submodule ℂ W) (E : Submodule ℂ W)
    (A : I → Submodule K V) (D : Submodule K V)
    (φ : Query ℚ Empty)
    (encode : bounded B E N → Query.holds id φ (Empty.elim : Empty → ℂ))
    (decode : Query.holds id φ (Empty.elim : Empty → K) → bounded A D N)
    (complex_case : E = ⨆ j, B j) : D = ⨆ i, A i := by
  apply (bounded_iff A D N hk).mp
  apply decode
  apply (lefschetz_query (id : ℚ → ℚ) ℂ K φ).mp
  exact encode ((bounded_iff B E N hc).mpr complex_case)

#print axioms selectImages
#print axioms transferQuery

end Q473.Lefschetz2032
