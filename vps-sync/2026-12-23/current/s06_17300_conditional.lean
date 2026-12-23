import Mathlib

namespace Q473.X17300
open Module LinearMap

variable {K : Type*} [Field K] {I : Type*} [Fintype I]
  {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, FiniteDimensional K (V i)]
  (m : I → ℕ) (B : ∀ i, V i →ₗ[K] V i)
  (A : Module.End K (∀ i, Fin (m i) → V i))
  (block : ∀ x i j, A x i j = B i (x i j))

include block in
theorem rank_sum :
    finrank K (range A) = ∑ i, m i * finrank K (range (B i)) := by
  let e : (∀ i, Fin (m i) → range (B i)) →ₗ[K] (∀ i, Fin (m i) → V i) :=
    { toFun := fun y i j => (y i j).val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective e := by
    intro x y h
    funext i j
    exact Subtype.ext (congrFun (congrFun h i) j)
  have hr : range A = range e := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fun i j => ⟨A x i j, x i j, (block x i j).symm⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      have pre : ∀ i j, ∃ z, B i z = (x i j).val := fun i j => (x i j).property
      choose z hz using pre
      refine ⟨z, ?_⟩
      funext i j
      exact (block z i j).trans (hz i j)
  rw [hr, ← (LinearEquiv.ofInjective e inj).finrank_eq, finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

include block in
theorem rank_one (hm : ∀ i, 0 < m i) (ha : finrank K (range A) = 1) :
    ∃ i, B i ≠ 0 ∧ m i = 1 ∧ finrank K (range (B i)) = 1 ∧
      ∀ j, j ≠ i → B j = 0 := by
  classical
  let f := fun i => m i * finrank K (range (B i))
  have hs : ∑ i, f i = 1 := (rank_sum m B A block).symm.trans ha
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra! h
    simp [h] at hs
  have he := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  rw [hs] at he
  have hone : f i = 1 := by omega
  have hz : ∑ j ∈ Finset.univ.erase i, f j = 0 := by omega
  have prod : m i = 1 ∧ finrank K (range (B i)) = 1 := by
    unfold f at hone
    exact ⟨Nat.eq_one_of_dvd_one ⟨finrank K (range (B i)), hone.symm⟩,
      Nat.eq_one_of_dvd_one ⟨m i, hone.symm.trans (Nat.mul_comm _ _)⟩⟩
  refine ⟨i, ?_, prod.1, prod.2, ?_⟩
  · intro h
    have ht := prod.2
    rw [h, LinearMap.range_zero, finrank_bot] at ht
    contradiction
  · intro j hj
    have h0 : f j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    unfold f at h0
    exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp
      ((Nat.mul_eq_zero.mp h0).resolve_left (hm j).ne'))

end Q473.X17300

