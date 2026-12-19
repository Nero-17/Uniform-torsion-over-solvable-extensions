import Q473.Polar.Gap

/-! Q473 §§3.2–3.4. Rational bases chosen inside the lattice. -/

namespace Q473.Polar

open Module Submodule

variable {V : Type*} [NormedAddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {L : AddSubgroup V} {n : ℕ}

private theorem basis_in_spanning_set (hrank : Module.finrank ℚ V = n)
    {s : Set V} (hs : ⊤ ≤ Submodule.span ℚ s) :
    ∃ b : Module.Basis (Fin n) ℚ V, ∀ k, b k ∈ s := by
  classical
  let b := Module.Basis.ofSpan hs
  cases @nonempty_fintype _ (Module.Finite.finite_basis b)
  let e := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b).symm.trans hrank)
  refine ⟨b.reindex e, fun k => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.ofSpan_subset hs ⟨e.symm k, rfl⟩

/-- The last minimum yields a rational basis of integral short vectors. -/
theorem short_basis_of_last_minimum (hrank : Module.finrank ℚ V = n) {r : ℝ}
    (hlast : n ≤ Module.finrank ℚ (shortSpan L r)) :
    ∃ b : Module.Basis (Fin n) ℚ V, ∀ k, b k ∈ L ∧ ‖b k‖ ≤ r := by
  have ht : shortSpan L r = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    simpa [hrank] using hlast
  exact basis_in_spanning_set hrank (s := {x : V | x ∈ L ∧ ‖x‖ ≤ r}) ht.ge

/-- Choose the least integral squared radius reaching rank i. The default
value above the rank plays no role in any minimum assertion. -/
noncomputable def latticeMinimum (L : AddSubgroup V) (i : ℕ) : ℝ := by
  classical
  exact if h : ∃ k : ℕ, i ≤ finrank ℚ (shortSpan L (Real.sqrt k)) then
    Real.sqrt (Nat.find h) else 0

theorem latticeMinimum_attained (hspan : Submodule.span ℚ (L : Set V) = ⊤)
    {i : ℕ} (hi : i ≤ finrank ℚ V) :
    i ≤ finrank ℚ (shortSpan L (latticeMinimum L i)) := by
  classical
  obtain ⟨b, hb⟩ := basis_in_spanning_set (n := finrank ℚ V) rfl hspan.ge
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ j, ‖b j‖ ^ 2)
  have ht : shortSpan L (Real.sqrt N) = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    refine ⟨hb j, Real.le_sqrt_of_sq_le ?_⟩
    exact (Finset.single_le_sum (f := fun a => ‖b a‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hN
  have hex : ∃ k : ℕ, i ≤ finrank ℚ (shortSpan L (Real.sqrt k)) := by
    refine ⟨N, ?_⟩
    rw [ht, finrank_top]
    exact hi
  rw [latticeMinimum, dite_eq_left hex]
  exact Nat.find_spec hex

/-- Integral squared lengths turn an arbitrary successful real radius
into a successful integral squared radius by rounding down. -/
theorem latticeMinimum_le (hint : ∀ x ∈ L, ∃ k : ℕ, ‖x‖ ^ 2 = (k : ℝ))
    {i : ℕ} (hi : 0 < i) {r : ℝ} (hr : i ≤ finrank ℚ (shortSpan L r)) :
    latticeMinimum L i ≤ r := by
  classical
  have hr0 : 0 ≤ r := by
    by_contra! hneg
    have empty : {x : V | x ∈ L ∧ ‖x‖ ≤ r} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
        hneg.not_ge ((norm_nonneg x).trans hx.2)
    rw [shortSpan, empty, Submodule.span_empty] at hr
    have : i ≤ 0 := by simpa using hr
    exact hi.not_ge this
  have hle : shortSpan L r ≤ shortSpan L (Real.sqrt ⌊r ^ 2⌋₊) := by
    apply Submodule.span_mono
    intro x hx
    obtain ⟨k, hk⟩ := hint x hx.1
    refine ⟨hx.1, Real.le_sqrt_of_sq_le ?_⟩
    rw [hk]
    apply Nat.cast_le.mpr
    apply Nat.le_floor
    rw [← hk]
    exact pow_le_pow_left₀ (norm_nonneg x) hx.2 _
  have hn := hr.trans (Submodule.finrank_mono hle)
  have hex : ∃ k : ℕ, i ≤ finrank ℚ (shortSpan L (Real.sqrt k)) := ⟨⌊r ^ 2⌋₊, hn⟩
  rw [latticeMinimum, dite_eq_left hex]
  exact (Real.sqrt_le_left hr0).mpr
    ((Nat.cast_le.mpr (Nat.find_min' hex hn)).trans (Nat.floor_le (sq_nonneg r)))

theorem latticeMinimum_ranks (hspan : Submodule.span ℚ (L : Set V) = ⊤)
    (hint : ∀ x ∈ L, ∃ k : ℕ, ‖x‖ ^ 2 = (k : ℝ)) {i : ℕ} (hi : i < finrank ℚ V)
    (hlt : latticeMinimum L i < latticeMinimum L (i + 1)) :
    MinimaRanks L i (latticeMinimum L i) (latticeMinimum L (i + 1)) :=
  MinimaRanks.of_closed_balls hlt (latticeMinimum_attained hspan hi.le)
    (fun _ h => latticeMinimum_le hint (Nat.succ_pos i) h)

theorem first_latticeMinimum_le (hint : ∀ x ∈ L, ∃ k : ℕ, ‖x‖ ^ 2 = (k : ℝ))
    {u : V} (hu : u ∈ L) (hne : u ≠ 0) : latticeMinimum L 1 ≤ ‖u‖ := by
  apply latticeMinimum_le hint Nat.zero_lt_one
  have hs : Submodule.span ℚ {u} ≤ shortSpan L ‖u‖ :=
    Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨hu, le_rfl⟩)
  have h := Submodule.finrank_mono hs
  rw [finrank_span_singleton hne] at h
  exact h

end Q473.Polar
