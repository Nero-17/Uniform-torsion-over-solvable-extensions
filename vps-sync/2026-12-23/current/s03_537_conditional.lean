import Mathlib

namespace Q473.Images537

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem ceiling_bounds (a n s j : ℕ) (hs : 0 < s) (hn : s < n)
    (hj : 1 ≤ j) (hjn : j ≤ n) :
    let t := a*n + s
    a ≤ (t+j-1)/n ∧ (t+j-1)/n ≤ a+1 ∧
    a ≤ (t+n-j)/n ∧ (t+n-j)/n ≤ a+1 := by
  dsimp only
  have pos : 0 < n := by omega
  have aux (x : ℕ) (lo : a*n ≤ x) (hi : x < a*n+n+n) :
      a ≤ x/n ∧ x/n ≤ a+1 := by
    refine ⟨(Nat.le_div_iff_mul_le pos).mpr lo, ?_⟩
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    simpa only [Nat.succ_mul, Nat.add_mul, one_mul] using hi
  exact ⟨(aux (a*n+s+j-1) (by omega) (by omega)).1, (aux (a*n+s+j-1) (by omega) (by omega)).2,
    aux (a*n+s+n-j) (by omega) (by omega)⟩

def diffs (B : Set (Module.End R V)) (L : Submodule R V) : Submodule R V :=
  Submodule.span R {z | ∃ b ∈ B, ∃ x ∈ L, z = b x - x}

theorem unchanged {I : Type*} (e : I → V) (gen : Submodule.span R (Set.range e) = ⊤)
    (p : R) (a : ℕ) (m : I → ℕ) (bound : ∀ i, m i ≤ a+1)
    (B U : Set (Module.End R V)) (sub : B ⊆ U)
    (minimum : ∀ i, p ^ m i • e i ∈ diffs B ⊤)
    (L : Submodule R V) (large : ∀ x, p • x ∈ L)
    (factor : ∀ u ∈ U, ∀ x ∈ L, ∃ b ∈ B, ∃ y : V, u x = b (x + p ^ (a+2) • y)) :
    (∀ y : V, p ^ (a+2) • y ∈ diffs B L) ∧ diffs U L = diffs B L := by
  have mult : diffs B ⊤ ≤ (diffs B L).comap (p • LinearMap.id : Module.End R V) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, hb, x, _, rfl⟩
    change p • (b x - x) ∈ diffs B L
    apply Submodule.subset_span
    exact ⟨b, hb, p • x, large x, by rw [map_smul, smul_sub]⟩
  have deep (y : V) : p ^ (a+2) • y ∈ diffs B L := by
    have inc : Submodule.span R (Set.range e) ≤
        (diffs B ⊤).comap (p ^ (a+1) • LinearMap.id : Module.End R V) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change p ^ (a+1) • e i ∈ diffs B ⊤
      have hh := (diffs B ⊤).smul_mem (p ^ (a+1-m i)) (minimum i)
      rw [smul_smul, ← pow_add, Nat.sub_add_cancel (bound i)] at hh
      exact hh
    rw [gen] at inc
    have h : p ^ (a+1) • y ∈ diffs B ⊤ := inc (show y ∈ (⊤ : Submodule R V) from trivial)
    rw [pow_succ' p (a+1), mul_smul]
    exact mult h
  refine ⟨deep, le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, x, hx, rfl⟩
    obtain ⟨b, hb, y, he⟩ := factor u hu x hx
    have hy : p ^ (a+2) • y ∈ L := by rw [pow_succ', mul_smul]; exact large _
    have hg : b (x + p ^ (a+2) • y) - (x + p ^ (a+2) • y) ∈ diffs B L :=
      Submodule.subset_span ⟨b, hb, _, L.add_mem hx hy, rfl⟩
    rw [he]
    have hsum := (diffs B L).add_mem hg (deep y)
    have cancel (z d : V) : z - (x + d) + d = z - x := by abel
    rw [cancel] at hsum
    exact hsum
  · apply Submodule.span_le.mpr
    rintro _ ⟨b, hb, x, hx, rfl⟩
    exact Submodule.subset_span ⟨b, sub hb, x, hx, rfl⟩

end Q473.Images537
