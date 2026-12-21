import K02

namespace Audit.L02

variable {R M ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype ι] [Fintype κ]

theorem normalized_products_periodic
    (p : R) (I : Submodule R M) (v : ι → κ → M)
    (e : ℕ → ι → κ → ℕ) (start period : ℕ)
    (deep : ∀ i j, ∃ c : ℕ, p ^ c • v i j ∈ I)
    (phase : ∀ i j, (∃ b : ℕ, ∀ n ≥ b, e (n + period) i j = e n i j) ∨
      (∀ c : ℕ, ∃ b : ℕ, ∀ n ≥ b, c ≤ e n i j))
    (inner : ∀ n ≥ start, I ≤ Submodule.span R
      (Set.range (fun i => ∑ j, p ^ (e n i j) • v i j))) :
    ∃ b : ℕ, ∀ n ≥ b, Submodule.span R
      (Set.range (fun i => ∑ j, p ^ (e (n + period) i j) • v i j)) =
      Submodule.span R (Set.range (fun i => ∑ j, p ^ (e n i j) • v i j)) := by
  classical
  refine Audit.K02.periodic_of_generators I
    (fun n => Submodule.span R (Set.range (fun i => ∑ j, p ^ (e n i j) • v i j)))
    (fun n i => ∑ j, p ^ (e n i j) • v i j) start period inner (fun _ _ => rfl) ?_
  intro i
  have term : ∀ j, ∃ b : ℕ, ∀ n ≥ b,
      p ^ (e (n + period) i j) • v i j - p ^ (e n i j) • v i j ∈ I := by
    intro j
    rcases phase i j with ⟨b, hb⟩ | grow
    · refine ⟨b, fun n hn => ?_⟩
      rw [hb n hn, sub_self]
      exact I.zero_mem
    · obtain ⟨c, hc⟩ := deep i j
      obtain ⟨b, hb⟩ := grow c
      have mem : ∀ m ≥ b, p ^ (e m i j) • v i j ∈ I := by
        intro m hm
        obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (hb m hm)
        rw [ha, Nat.add_comm c a, pow_add, mul_smul]
        exact I.smul_mem _ hc
      exact ⟨b, fun n hn => I.sub_mem (mem (n + period) (by omega)) (mem n hn)⟩
  choose bound hb using term
  refine ⟨Finset.univ.sup bound, fun n hn => ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact I.sum_mem (fun j hj => hb j n ((Finset.le_sup (f := bound) hj).trans hn))

end Audit.L02
