import s04_979_polynomial_witness

namespace Q473Plus.Effect.Search979.Witness

set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000

theorem round_length_bound {A : Type*} (alphabet : List A) (N : ℕ)
    (w : List A) (hw : w ∈ round alphabet N) : w.length ≤ N := by
  induction N generalizing w with
  | zero =>
    simp only [round, List.mem_singleton] at hw
    subst w
    exact le_rfl
  | succ n ih =>
    rw [round] at hw
    rcases List.mem_cons.mp hw with rfl | h
    · exact Nat.zero_le _
    · obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_le_succ (ih v hv)

variable (K : Type) [Encodable K] {R : Type*}
  (simulate : Presentation K → ℕ → Option R)

/-- Each decoded input is retained alongside each successful output.
All smaller fuel values are tested again even when successes can disappear. -/
def diagonal (N : ℕ) : List (Presentation K × R) :=
  ((round [()] N).filterMap (decode K)).flatMap fun x =>
    ((List.range (N + 1)).filterMap (simulate x)).map (Prod.mk x)

theorem mem_diagonal (N : ℕ) (x : Presentation K) (result : R) :
    (x, result) ∈ diagonal K simulate N ↔
      ∃ w : List Unit, w.length ≤ N ∧ decode K w = some x ∧
        ∃ t ≤ N, simulate x t = some result := by
  unfold diagonal
  constructor
  · intro h
    obtain ⟨y, hy, hp⟩ := List.mem_flatMap.mp h
    obtain ⟨z, hz, heq⟩ := List.mem_map.mp hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨w, hw, hd⟩ := List.mem_filterMap.mp hy
    obtain ⟨t, ht, hs⟩ := List.mem_filterMap.mp hz
    exact ⟨w, round_length_bound _ _ _ hw, hd, t,
      Nat.le_of_lt_succ (List.mem_range.mp ht), hs⟩
  · rintro ⟨w, hw, hd, t, ht, hs⟩
    have hw' := reaches [()] (fun a => by cases a; simp) w N hw
    exact List.mem_flatMap.mpr ⟨x, List.mem_filterMap.mpr ⟨w, hw', hd⟩,
      List.mem_map.mpr ⟨result, List.mem_filterMap.mpr
        ⟨t, List.mem_range.mpr (Nat.lt_succ_of_le ht), hs⟩, rfl⟩⟩

theorem persistent_diagonal (x : Presentation K) (t : ℕ) (result : R)
    (success : simulate x t = some result) :
    ∀ N ≥ max (encode K x).length t, (x, result) ∈ diagonal K simulate N := by
  intro N hN
  exact (mem_diagonal K simulate N x result).mpr
    ⟨encode K x, (le_max_left _ _).trans hN, recover K x,
      t, (le_max_right _ _).trans hN, success⟩

#print axioms round_length_bound
#print axioms mem_diagonal
#print axioms persistent_diagonal

end Q473Plus.Effect.Search979.Witness
