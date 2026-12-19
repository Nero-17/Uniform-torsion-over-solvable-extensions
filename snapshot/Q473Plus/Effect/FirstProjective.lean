import Mathlib
namespace Q473Plus.Effect.RankTables
variable {k : Type} [Field k] {n : ℕ}

noncomputable def firstProjective (x : Fin n → k) (h : x ≠ 0) : Fin n := by
  classical
  exact (Finset.univ.filter (fun i => x i ≠ 0)).min' (by
    by_contra hem
    apply h
    funext i
    by_contra hi
    exact hem ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)

theorem firstProjective_spec (x : Fin n → k) (h : x ≠ 0) :
    x (firstProjective x h) ≠ 0 ∧ ∀ i, x i ≠ 0 → firstProjective x h ≤ i := by
  classical
  have hm : firstProjective x h ∈ Finset.univ.filter (fun i => x i ≠ 0) := by
    unfold firstProjective
    apply Finset.min'_mem
  refine ⟨(Finset.mem_filter.mp hm).2, fun i hi => ?_⟩
  unfold firstProjective
  apply Finset.min'_le
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩

theorem firstProjective_congr {x y : Fin n → k} (hx : x ≠ 0) (hy : y ≠ 0)
    (e : ∀ i, x i ≠ 0 ↔ y i ≠ 0) : firstProjective x hx = firstProjective y hy :=
  le_antisymm ((firstProjective_spec x hx).2 _ ((e _).mpr (firstProjective_spec y hy).1))
    ((firstProjective_spec y hy).2 _ ((e _).mp (firstProjective_spec x hx).1))

noncomputable def normalizeProjective (x : Fin n → k) (h : x ≠ 0) : Fin n → k :=
  fun i => x i / x (firstProjective x h)

theorem normalizeProjective_spec (x : Fin n → k) (h : x ≠ 0) :
    normalizeProjective x h (firstProjective x h) = 1 ∧
    ∀ i < firstProjective x h, normalizeProjective x h i = 0 := by
  refine ⟨div_self (firstProjective_spec x h).1, fun i hi => ?_⟩
  have h0 : x i = 0 := by
    by_contra hn
    exact hi.not_ge ((firstProjective_spec x h).2 i hn)
  simp [normalizeProjective, h0]

theorem normalizeProjective_scale (x : Fin n → k) (h : x ≠ 0) (a : k) (ha : a ≠ 0) :
    normalizeProjective (a • x) (smul_ne_zero ha h) = normalizeProjective x h := by
  have he := firstProjective_congr (smul_ne_zero ha h) h (fun i => by simp [ha])
  funext i
  unfold normalizeProjective
  rw [he]
  exact mul_div_mul_left _ _ ha

theorem normalizeProjective_aut (x : Fin n → k) (h : x ≠ 0) (σ : k ≃+* k)
    (hs : σ ∘ x ≠ 0 := by
      intro e
      apply h
      funext i
      exact σ.injective ((congrFun e i).trans (map_zero σ).symm)) :
    normalizeProjective (σ ∘ x) hs = σ ∘ normalizeProjective x h := by
  have he := firstProjective_congr hs h (fun i => by simp)
  funext i
  simp [normalizeProjective, he]
end Q473Plus.Effect.RankTables
