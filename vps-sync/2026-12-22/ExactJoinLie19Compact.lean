import Mathlib

namespace Q473Plus.Lie.Greenberg

theorem nested_closed {X : Type} [TopologicalSpace X] [CompactSpace X]
    (S : ℕ → Set X) (closed : ∀ n, IsClosed (S n))
    (mono : Antitone S) (nonempty : ∀ n, (S n).Nonempty) :
    ∃ x, ∀ n, x ∈ S n := by
  classical
  by_contra h
  have cover : (Set.univ : Set X) ⊆ ⋃ n, (S n)ᶜ := by
    intro x _
    by_contra hx
    apply h
    refine ⟨x, fun n => ?_⟩
    by_contra hn
    exact hx (Set.mem_iUnion.mpr ⟨n, hn⟩)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun n => (S n)ᶜ) (fun n => (closed n).isOpen_compl) cover
  obtain ⟨x, hx⟩ := nonempty (t.sup id)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
  obtain ⟨hnt, hxn⟩ := Set.mem_iUnion.mp hn
  exact hxn (mono (Finset.le_sup (f := id) hnt) hx)

theorem padic_near_closed {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) (n : ℕ) :
    IsClosed {b : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ b - a} := by
  have he : {b : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ b - a} =
      Set.range (fun c : ℤ_[p] => (p : ℤ_[p]) ^ n * c + a) := by
    ext b
    constructor
    · rintro ⟨c, hc⟩
      change b - a = (p : ℤ_[p])^n * c at hc
      exact ⟨c, (eq_sub_iff_add_eq.mp hc.symm)⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, add_sub_cancel_right _ _⟩
  rw [he]
  exact (isCompact_range (by fun_prop :
    Continuous (fun c : ℤ_[p] => (p : ℤ_[p]) ^ n * c + a))).isClosed

theorem padic_eq_zero_of_all_pow_dvd {p : ℕ} [Fact p.Prime]
    (b : ℤ_[p]) (h : ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ b) : b = 0 := by
  by_contra hb
  have hv := (PadicInt.mem_span_pow_iff_le_valuation b hb
    (b.valuation + 1)).mp (Ideal.mem_span_singleton.mpr (h (b.valuation + 1)))
  exact Nat.not_succ_le_self _ hv

theorem compact_approximation {p : ℕ} [Fact p.Prime] {σ ι : Type} [Finite σ]
    (F : (σ → ℤ_[p]) → ι → ℤ_[p]) (hc : ∀ i, Continuous fun y => F y i)
    (x : σ → ℤ_[p]) (r : ℕ)
    (approx : ∀ m : ℕ, ∃ y, (∀ j, (p : ℤ_[p])^r ∣ y j - x j) ∧
      ∀ i, (p : ℤ_[p])^m ∣ F y i) :
    ∃ y, (∀ j, (p : ℤ_[p])^r ∣ y j - x j) ∧ ∀ i, F y i = 0 := by
  let S := fun m : ℕ => {y : σ → ℤ_[p] | (∀ j, (p : ℤ_[p])^r ∣ y j - x j) ∧
    ∀ i, (p : ℤ_[p])^m ∣ F y i}
  have closed (m : ℕ) : IsClosed (S m) := by
    have eq : S m = (⋂ j, {y | (p : ℤ_[p])^r ∣ y j - x j}) ∩
        (⋂ i, {y | (p : ℤ_[p])^m ∣ F y i - 0}) := by
      ext y
      simp [S]
    rw [eq]
    exact (isClosed_iInter fun j => (padic_near_closed (x j) r).preimage
      (continuous_apply j)).inter
        (isClosed_iInter fun i => (padic_near_closed (0 : ℤ_[p]) m).preimage (hc i))
  have mono : Antitone S := by
    intro a b hab y hy
    exact ⟨hy.1,fun i => (pow_dvd_pow _ hab).trans (hy.2 i)⟩
  obtain ⟨y,hy⟩ := nested_closed S closed mono approx
  exact ⟨y,(hy 0).1,fun i => padic_eq_zero_of_all_pow_dvd _ (fun n => (hy n).2 i)⟩

end Q473Plus.Lie.Greenberg
