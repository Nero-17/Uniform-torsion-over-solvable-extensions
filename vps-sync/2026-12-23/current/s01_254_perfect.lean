import Mathlib

open Module

theorem fixed_lattice_perfect_254 {R K L : Type*} [CommRing R] [Field K]
    [Algebra R K] [LieRing L] [LieAlgebra R L] [LieAlgebra K L]
    [IsScalarTower R K L] [FiniteDimensional K L]
    (ℓ : R) (clearDen : ∀ c : K, ∃ n : ℕ, ∃ b : R, (ℓ ^ n) • c = algebraMap R K b)
    (P : ℕ → Submodule R L) (r : ℕ)
    (rank : finrank K (Submodule.span K (P 0 : Set L)) = r)
    (fg : (P r).FG) (down : ∀ i, P (i+1) ≤ P i)
    (step : ∀ i, P (i+1) = Submodule.span R
      {z | ∃ x ∈ P i, ∃ y ∈ P i, ⁅x,y⁆ = z}) :
    Submodule.span K (P (r+1) : Set L) = Submodule.span K (P r : Set L) ∧
    ∃ a : ℕ, ∀ x ∈ P r, (ℓ ^ a) • x ∈ P (r+1) := by
  classical
  let V := fun i => Submodule.span K (P i : Set L)
  have dec (i : ℕ) : V (i+1) ≤ V i := Submodule.span_mono (down i)
  have stable (i : ℕ) (h : V (i+1) = V i) : V (i+2) = V (i+1) := by
    refine le_antisymm (dec (i+1)) (Submodule.span_le.mpr ?_)
    change P (i+1) ≤ (V (i+2)).restrictScalars R
    rw [step i]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    have hx' : x ∈ V (i+1) := by rw [h]; exact Submodule.subset_span hx
    have hy' : y ∈ V (i+1) := by rw [h]; exact Submodule.subset_span hy
    change ⁅x,y⁆ ∈ V (i+2)
    refine Submodule.span_induction₂
      (p := fun u v _ _ => ⁅u,v⁆ ∈ V (i+2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx' hy'
    · intro u v hu hv
      apply Submodule.subset_span
      change ⁅u,v⁆ ∈ P (i+2)
      rw [step (i+1)]
      exact Submodule.subset_span ⟨u,hu,v,hv,rfl⟩
    · intros; simp
    · intros; simp
    · intro u v w _ _ _ hu hv
      rw [add_lie]
      exact (V _).add_mem hu hv
    · intro u v w _ _ _ hv hw
      rw [lie_add]
      exact (V _).add_mem hv hw
    · intro c u v _ _ hu
      rw [smul_lie]
      exact (V _).smul_mem c hu
    · intro c u v _ _ hv
      rw [lie_smul]
      exact (V _).smul_mem c hv
  have bound (i : ℕ) : V (i+1) = V i ∨ finrank K (V i) + i ≤ r := by
    induction i with
    | zero => exact Or.inr (by simpa [V] using rank.le)
    | succ i ih =>
      rcases ih with h | h
      · exact Or.inl (stable i h)
      by_cases e : V (i+1) = V i
      · exact Or.inl (stable i e)
      have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (dec i) e)
      exact Or.inr (by omega)
  have eq : V (r+1) = V r := by
    rcases bound r with h | h
    · exact h
    exact Submodule.eq_of_le_of_finrank_le (dec r) (by omega)
  refine ⟨eq, ?_⟩
  let Q := P (r+1)
  have raisePow {x : L} {m n : ℕ} (h : ℓ ^ m • x ∈ Q) (le : m ≤ n) :
      ℓ ^ n • x ∈ Q := by
    rw [← Nat.sub_add_cancel le, pow_add, mul_smul]
    exact Q.smul_mem _ h
  have clearOne (x : L) (hx : x ∈ P r) : ∃ n : ℕ, ℓ ^ n • x ∈ Q := by
    have mem : x ∈ Submodule.span K (Q : Set L) := by
      change x ∈ V (r+1)
      rw [eq]
      exact Submodule.subset_span hx
    refine Submodule.span_induction (p := fun y _ => ∃ n : ℕ, ℓ ^ n • y ∈ Q)
      ?_ ?_ ?_ ?_ mem
    · intro y hy
      exact ⟨0, by simpa using (show y ∈ Q from hy)⟩
    · exact ⟨0, by simp⟩
    · rintro u v _ _ ⟨a,ha⟩ ⟨b,hb⟩
      refine ⟨max a b, ?_⟩
      rw [smul_add]
      exact Q.add_mem (raisePow ha (le_max_left _ _)) (raisePow hb (le_max_right _ _))
    · rintro c y _ ⟨a,ha⟩
      obtain ⟨n,b,hb⟩ := clearDen c
      refine ⟨a+n, ?_⟩
      rw [pow_add, mul_smul, ← smul_assoc (ℓ ^ n) c y, hb, algebraMap_smul, smul_comm (ℓ ^ a) b]
      exact Q.smul_mem b ha
  obtain ⟨S,hS⟩ := fg
  choose! f hf using clearOne
  refine ⟨S.sup f, ?_⟩
  intro x hx
  rw [← hS] at hx
  refine Submodule.span_induction (p := fun y _ => ℓ ^ S.sup f • y ∈ Q) ?_ ?_ ?_ ?_ hx
  · intro y hy
    have mem : y ∈ P r := hS ▸ (show y ∈ Submodule.span R (↑S : Set L) from Submodule.subset_span hy)
    exact raisePow (hf y mem) (Finset.le_sup (f := f) hy)
  · simp
  · intro u v _ _ hu hv
    rw [smul_add]
    exact Q.add_mem hu hv
  · intro c y _ hy
    rw [smul_comm (ℓ ^ S.sup f) c]
    exact Q.smul_mem c hy
