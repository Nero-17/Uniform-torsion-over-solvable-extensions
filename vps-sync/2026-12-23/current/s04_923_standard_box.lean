import Mathlib

namespace Q473.StandardBox923

variable {σ : Type*} (G : Finset (σ →₀ ℕ))

def standard : Set (σ →₀ ℕ) := {d | ¬ ∃ g ∈ G, g ≤ d}

def pure : Prop := ∀ i : σ, ∃ n : ℕ, ∃ g ∈ G, g ≤ Finsupp.single i n

/-- The coordinatewise maximum of the input gives a box without any
choice of witnesses for the pure powers. -/
noncomputable def bound : σ →₀ ℕ := G.sup id

theorem bounded (h : pure G) {d : σ →₀ ℕ} (hd : d ∈ standard G) :
    d ≤ bound G := by
  intro i
  obtain ⟨n, g, hg, hgn⟩ := h i
  have hgb : g ≤ bound G := Finset.le_sup (f := id) hg
  by_contra hr
  apply hd
  refine ⟨g, hg, ?_⟩
  intro j
  by_cases he : j = i
  · subst j
    exact (hgb i).trans (le_of_not_ge hr)
  · have hj := hgn j
    rw [Finsupp.single_eq_of_ne he] at hj
    exact hj.trans (Nat.zero_le _)

section
variable [DecidableEq σ]

noncomputable def enumerate : Finset (σ →₀ ℕ) :=
  (Finset.Icc (0 : σ →₀ ℕ) (bound G)).filter fun d => ¬ ∃ g ∈ G, g ≤ d

theorem mem_enumerate (h : pure G) (d : σ →₀ ℕ) :
    d ∈ enumerate G ↔ d ∈ standard G := by
  rw [enumerate, Finset.mem_filter]
  exact ⟨fun hh => hh.2, fun hd =>
    ⟨Finset.mem_Icc.mpr ⟨fun i => Nat.zero_le (d i), bounded G h hd⟩, hd⟩⟩

end

theorem finite_iff : (standard G).Finite ↔ pure G := by
  classical
  constructor
  · intro hf i
    let b := hf.toFinset.sup (fun d => d i)
    refine ⟨b + 1, ?_⟩
    by_contra hn
    have hm : Finsupp.single i (b + 1) ∈ hf.toFinset := hf.mem_toFinset.mpr hn
    have hh : (Finsupp.single i (b + 1) : σ →₀ ℕ) i ≤ b :=
      Finset.le_sup (f := fun d : σ →₀ ℕ => d i) hm
    rw [Finsupp.single_eq_same] at hh
    exact Nat.not_succ_le_self b hh
  · intro h
    exact (enumerate G).finite_toSet.subset fun d hd => (mem_enumerate G h d).mpr hd

theorem constant_leading (hz : 0 ∈ G) : standard G = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro d hd
  exact hd ⟨0, hz, fun i => Nat.zero_le (d i)⟩

theorem no_variables [IsEmpty σ] : (standard G).Finite :=
  (finite_iff G).mpr fun i => isEmptyElim i

end Q473.StandardBox923
