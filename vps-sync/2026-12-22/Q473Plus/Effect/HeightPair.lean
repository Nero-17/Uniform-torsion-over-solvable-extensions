import Q473Plus.Effect.ChangeFrame
namespace Q473Plus.Effect
open Height
variable {K S J L : Type} [Field K] [Field S] [Algebra K S] [Field L] [Algebra K L]
    (A : J → Subalgebra K S) (h t : J → Sˣ) {l b : ℕ}
    (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))

theorem chart_nz (hh : ∀ k, H k ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (j : J) (v : A j →ₐ[K] L) : ∃ i, v ((H i).2 j) ≠ 0 :=
  tuple_coordinates A h t (fun _ : Unit => j) (fun _ => v) H hh pivot ()

theorem word_nz (hh : ∀ k, H k ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (j : J) (v : A j →ₐ[K] L) (n : ℕ) :
    (fun w : Fin n → Fin l => ∏ k, v ((H (w k)).2 j)) ≠ 0 := by
  obtain ⟨q,hq⟩ := chart_nz A h t H hh pivot j v
  intro bad
  exact (Finset.prod_ne_zero_iff.mpr (fun _ _ => hq) :
    (∏ _ : Fin n, v ((H q).2 j)) ≠ 0) (congrFun bad (fun _ => q))

noncomputable def pairHeight [NumberField K] [Finite J] (b c : ℕ) (j : J) (v : A j →ₐ[K] K) :=
  logHeight (fun w : Fin (b+c) → Fin l => ∏ k, v ((H (w k)).2 j)) -
  logHeight (fun p : J × Fin l => v ((T p.1).2 j) * v ((H p.2).2 j)^c)

theorem pair_change [NumberField K] [Finite J] (hh : ∀ k, H k ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (ht : ∀ k, T k ∈ tupleSpace A h t (b,-1)) (units : ∀ j, IsUnit ((T j).2 j))
    (c : ℕ) (i j : J) (R : Subalgebra K S) (hi : A i ≤ R) (hj : A j ≤ R) (v : R →ₐ[K] K) :
    pairHeight A H T b c i (v.comp (Subalgebra.inclusion hi)) =
    pairHeight A H T b c j (v.comp (Subalgebra.inclusion hj)) := by
  let x := v.comp (Subalgebra.inclusion hi)
  let y := v.comp (Subalgebra.inclusion hj)
  have hm (q r) : x ((H q).2 i) * y ((H r).2 j) = x ((H r).2 i) * y ((H q).2 j) :=
    value_minor A h t _ _ _ (hh q) (hh r) i j R hi hj v
  have tm (q r) : x ((T q).2 i) * y ((T r).2 j) = x ((T r).2 i) * y ((T q).2 j) :=
    value_minor A h t _ _ _ (ht q) (ht r) i j R hi hj v
  unfold pairHeight
  congr 1
  · apply frame_height _ _ (word_nz A h t H hh pivot i x _) (word_nz A h t H hh pivot j y _)
    intro a d
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun k _ => hm (a k) (d k))
  · apply frame_height _ _ (twist_nonzero A H T units i x (chart_nz A h t H hh pivot i x) c)
      (twist_nonzero A H T units j y (chart_nz A h t H hh pivot j y) c)
    intro a d
    rw [mul_mul_mul_comm,← mul_pow]
    change x ((T a.1).2 i) * y ((T d.1).2 j) * (x ((H a.2).2 i) * y ((H d.2).2 j)) ^ c = _
    rw [tm,hm,mul_pow,mul_mul_mul_comm]
    rfl
end Q473Plus.Effect
