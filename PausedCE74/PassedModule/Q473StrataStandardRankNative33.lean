import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

theorem standardOnNative33 {σ ι : Type*} (m : ι → σ →₀ ℕ) (S : Finset σ) :
    (∀ e : σ →₀ ℕ, e.support ⊆ S → ∀ i, ¬ m i ≤ e) ↔
    ∀ i, ¬ (m i).support ⊆ S := by
  constructor
  · intro h i hi
    exact h (m i) hi i le_rfl
  · intro h e he i hle
    apply h i
    intro x hx
    apply he
    rw [Finsupp.mem_support_iff] at hx ⊢
    exact ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hx) (hle x))

theorem largeSupportNative33 {σ ι : Type*} [Fintype σ] [Fintype ι]
    (m : ι → σ →₀ ℕ) (e : σ →₀ ℕ) (standard : ∀ i, ¬ m i ≤ e) :
    ∃ (S : Finset σ), (∀ i, ¬ (m i).support ⊆ S) ∧
      ∀ x ∉ S, e x < Finset.univ.sup (fun i => m i x) := by
  classical
  let S := Finset.univ.filter (fun x => Finset.univ.sup (fun i => m i x) ≤ e x)
  refine ⟨S,?_,?_⟩
  · intro i hi
    apply standard i
    intro x
    by_cases hx : x ∈ (m i).support
    · exact le_trans (Finset.le_sup (f := fun j => m j x) (Finset.mem_univ i))
        (Finset.mem_filter.mp (hi hx)).2
    · have hz : m i x = 0 := by
        by_contra h
        exact hx (Finsupp.mem_support_iff.mpr h)
      rw [hz]
      exact Nat.zero_le _
  · intro x hx
    exact lt_of_not_ge (fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

noncomputable def standardRankNative33 {σ ι : Type*} [Fintype σ]
    (m : ι → σ →₀ ℕ) : WithBot ℕ := by
  classical
  exact (Finset.univ.powerset.filter (fun S : Finset σ => ∀ i, ¬ (m i).support ⊆ S)).sup
    (fun S => (S.card : WithBot ℕ))

theorem standardRankEqNative33 {σ ι κ : Type*} [Fintype σ]
    (m : ι → σ →₀ ℕ) (n : κ → σ →₀ ℕ)
    (eq : ∀ e, (∀ i, ¬ m i ≤ e) ↔ (∀ j, ¬ n j ≤ e)) :
    standardRankNative33 m = standardRankNative33 n := by
  classical
  have pred : (fun S : Finset σ => ∀ i, ¬ (m i).support ⊆ S) =
      (fun S : Finset σ => ∀ j, ¬ (n j).support ⊆ S) := by
    funext S
    apply propext
    rw [← standardOnNative33 m S, ← standardOnNative33 n S]
    exact forall_congr' (fun e => imp_congr_right fun _ => eq e)
  unfold standardRankNative33
  simp only [pred]

#print axioms standardRankEqNative33
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
