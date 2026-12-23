import Q473Plus.Exact.PairScaling

open Matrix Filter
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {N I J S : Type} [Fintype N] [DecidableEq N]
    [Fintype I] [Finite J] [Finite S] [DecidableEq I]

theorem pair_outer411 (U : Matrix N N ℚ_[p]) (phase : ℕ → S)
    (D : ℕ → I → ℤ) (T : N → Finset I) (ht : ∀ l, (T l).Nonempty)
    (L : ℕ → Submodule ℤ_[p] (N → ℚ_[p])) (v : S → J → I → N → ℚ_[p])
    (gen : ∀ᶠ n in atTop, L n = Submodule.span ℤ_[p] (Set.range fun j =>
      ∑ i, (p : ℚ_[p]) ^ D n i • v (phase n) j i))
    (support : ∀ s j i l, (U *ᵥ v s j i) l ≠ 0 → i ∈ T l) :
    let e := fun n l => (T l).inf' (ht l) (D n)
    ∃ B : Submodule ℤ_[p] (N → ℚ_[p]), B.FG ∧
      Submodule.span ℚ_[p] (B : Set (N → ℚ_[p])) = ⊤ ∧
      ∀ᶠ n in atTop, (L n).map
        ((Matrix.toLin' (diagonal (fun l => (p : ℚ_[p]) ^ (-e n l)) * U)).restrictScalars ℤ_[p]) ≤ B := by
  intro e
  let b := Pi.basisFun ℚ_[p] N
  let w : S × J × I × N → N → ℚ_[p] :=
    fun t => Pi.single t.2.2.2 ((U *ᵥ v t.1 t.2.1 t.2.2.1) t.2.2.2)
  let B := Submodule.span ℤ_[p] (Set.range b ∪ Set.range w)
  refine ⟨B, Submodule.fg_span ((Set.finite_range b).union (Set.finite_range w)), ?_, ?_⟩
  · apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    exact fun _ hx => Submodule.subset_span (Or.inl hx)
  · filter_upwards [gen] with n hn
    rw [hn, pair_scaling U (D n) (e n) (v (phase n)) T (support (phase n))]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply B.sum_mem
    intro t _
    let z : ℤ := if t.1 ∈ T t.2 then D n t.1 - e n t.2 else 0
    have hz : 0 ≤ z := by
      unfold z
      split
      · exact sub_nonneg.mpr (Finset.inf'_le (D n) (by assumption))
      · exact le_rfl
    have hw : w (phase n, j, t.1, t.2) ∈ B :=
      Submodule.subset_span (Or.inr ⟨_, rfl⟩)
    have h := B.smul_mem ((p : ℤ_[p]) ^ z.toNat) hw
    rw [← IsScalarTower.algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ z.toNat),
      map_pow, map_natCast, ← zpow_natCast, Int.toNat_of_nonneg hz] at h
    exact h

end Q473Plus.Exact
