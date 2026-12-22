import Q473Plus.Effect.MarkedMatch
namespace Q473Plus.Effect.Coleman
theorem discrete_of_integer_energy {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    (L : AddSubgroup V) (integer : ∀ x ∈ L, ∃ n : ℕ, ‖x‖^2 = n)
    (embed : (Fin 4 → V) →+ W) (norm : ∀ x, energy x = ‖embed x‖^2) :
    DiscreteTopology (embed '' (fourIntegral L : Set (Fin 4 → V))) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  rw [Metric.isOpen_iff]
  intro y hy
  obtain rfl := Set.mem_singleton_iff.mp hy
  refine ⟨1,one_pos,?_⟩
  intro z hz
  rw [Set.mem_singleton_iff]
  by_contra ne
  have lt : ‖z.val - y.val‖ < 1 := by
    rw [← dist_eq_norm]
    exact hz
  obtain ⟨u,hu,eu⟩ := z.property
  obtain ⟨v,hv,ev⟩ := y.property
  have pos : 0 < ‖z.val - y.val‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => ne (Subtype.ext e)))
  have integral (i : Fin 4) := integer ((u-v) i) ((fourIntegral L).sub_mem hu hv i)
  choose a ha using integral
  have eq : ((∑ i, a i : ℕ) : ℝ) = ‖z.val - y.val‖^2 := by
    rw [← eu,← ev,← map_sub,← norm,Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => (ha i).symm
  have h : ((∑ i, a i : ℕ) : ℝ) < 1 := by rw [eq]; nlinarith
  have h0 : (∑ i, a i : ℕ) < 1 := by exact_mod_cast h
  rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0),Nat.cast_zero] at eq
  nlinarith
end Q473Plus.Effect.Coleman
