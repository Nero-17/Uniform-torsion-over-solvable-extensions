import Mathlib
open Filter
namespace Q473.CE74.S102565Positive

theorem simultaneous {D : Type*} [AddCommGroup D]
    (P L : D) (q : ℕ) (E : Finset D) (generated : D → Prop)
    (hP : ∀ A : D, ∀ᶠ n : ℕ in atTop, generated (n • P + A))
    (hq : ∀ᶠ n : ℕ in atTop, generated (n • (q • P) - q • L)) :
    ∃ n : ℕ, 0 < n ∧ ∃ H : D, H = n • P ∧ generated (q • H - q • L) ∧
      generated H ∧ ∀ A ∈ E, generated (H + A) := by
  have allE : ∀ᶠ n : ℕ in atTop, ∀ A ∈ E, generated (n • P + A) := by
    classical
    induction E using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      filter_upwards [hP a, ih] with n hn hs A hA
      rcases Finset.mem_insert.mp hA with rfl | h
      · exact hn
      · exact hs A h
  obtain ⟨n, hn, hqL, hg, he⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hq.and ((hP 0).and allE))).exists
  refine ⟨n, hn, n • P, rfl, ?_, by simpa using hg, he⟩
  rw [smul_comm q n P]
  exact hqL

end Q473.CE74.S102565Positive
