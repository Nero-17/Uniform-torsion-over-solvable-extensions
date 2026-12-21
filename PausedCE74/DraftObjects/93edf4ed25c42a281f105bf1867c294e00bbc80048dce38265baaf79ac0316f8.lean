import ExactJoinFinite19Character

namespace Q473Plus.Lie.Primes
open Q473.GroupTheory Q473.Rank Q473.Limit

theorem character_line_pullback_index {Γ G k : Type} [Group Γ] [Group G] [Finite G]
    [Field k] [Finite k] {g : ℕ} [Nonempty (Fin (2*g))]
    (q : Γ →* G) (hq : Function.Surjective q)
    (A : G →* Matrix (Fin (2*g)) (Fin (2*g)) k)
    (x : Fin (2*g) → k) (hx : x ≠ 0) (h : ℕ)
    (hfix : ∀ u ∈ Subgroup.derivedSeries G h, (A u).mulVec x = x)
    (d : ℕ) :
    ∃ (H : Subgroup G) (χ : H → AlgebraicClosure k),
      let L := IntermediateField.adjoin k (Set.range χ)
      (H.comap q).index = H.index ∧ q.ker ≤ H.comap q ∧
      (H.comap q).index ≤ (2*g)^2 * ((2*g)^2).factorial ∧
      d * (H.comap q).index ≤ d * ((2*g)^2 * ((2*g)^2).factorial) ∧
      Module.finrank k L ≤ 2*g ∧
      ∃ w : Fin (2*g) → L, w ≠ 0 ∧
        ∀ u : Γ, u ∈ H.comap q → ∃ a : L,
          ((A (q u)).map (algebraMap k L)).mulVec w = a • w := by
  classical
  obtain ⟨H, χ, hi, hd, _, _, hr, _, ψ, _, w, _, _, hw, he, _, _⟩ :=
    character_field_power_witness A x hx h hfix d
  have eq : (H.comap q).index = H.index :=
    by rw [Subgroup.index_comap_of_surjective _ _ hq]
  refine ⟨H, χ, eq, ?_, by rw [eq]; exact hi, ?_, hr, w, hw, ?_⟩
  · intro u hu
    change q u ∈ H
    rw [show q u = 1 from hu]
    exact H.one_mem
  · rw [eq]
    exact hd
  · intro u hu
    exact ⟨ψ ⟨q u, hu⟩, he ⟨q u, hu⟩⟩

end Q473Plus.Lie.Primes

