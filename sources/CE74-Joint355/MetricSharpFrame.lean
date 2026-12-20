import Q473Plus.Effect.ProjectiveCover
namespace Q473Plus.Effect.Coleman
open Module Q473.Polar Q473Plus.Effect.RankTables CornerTransport MulOpposite
variable {R Y W : Type*} [NormedRing R] [NormedSpace ℚ R] [FiniteDimensional ℚ R]
  [StarRing R] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [Finite Y] {m C disc : ℕ}

theorem sharp_metric_frame (L : Subring R) [Module.Finite ℤ L.toAddSubgroup]
    (starClosed : ∀ z ∈ L, star z ∈ L)
    (hm : 0 < m) (hcard : Nat.card Y ≤ C)
    (hrank : 0 < finrank ℤ L.toAddSubgroup) (hcap : finrank ℤ L.toAddSubgroup ≤ 4*m^2)
    (unit : ‖(1:R)‖ = Real.sqrt (2*m))
    (integer : ∀ x ∈ L.toAddSubgroup, ∃ n : ℕ, ‖x‖^2 = n)
    (embed : (Fin 4 → R) →+ W) (norm : ∀ x, energy x = ‖embed x‖^2)
    (discrete : DiscreteTopology (embed '' (fourIntegral L.toAddSubgroup : Set (Fin 4 → R))))
    (point : L → PolarPrime (primeCutoff C) → Y)
    (polar : ∀ z : L, ∀ s t : PolarPrime (primeCutoff C), point z s = point z t →
      ∃ f : (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R),
        (∀ x, f x ∈ fourIntegral L.toAddSubgroup ↔ x ∈ fourIntegral L.toAddSubgroup) ∧
        ∀ x, energy (reblock (polarT t.prime.ne_zero t.a t.c (skew z.val)) (f x)) =
          energy (reblock (polarT s.prime.ne_zero s.a s.c (skew z.val)) x)) :
    ∃ b : Fin (finrank ℤ L.toAddSubgroup) → L, (∀ i, ‖(b i : R)‖ ≤ ((primeCutoff C : ℝ)^2)^(4*m^2-1) * Real.sqrt (2*m)) ∧
      (∀ x : L, ∃ n : ℤ, n ≠ 0 ∧ ∃ c : Fin (finrank ℤ L.toAddSubgroup) → ℤ,
        n • x = ∑ i, c i • b i) ∧
      (∀ c : Fin (finrank ℤ L.toAddSubgroup) → ℤ, (∑ i, c i • b i) = 0 → c = 0) := by
  obtain ⟨μ,hμ⟩ := integral_minima L.toAddSubgroup integer
  have first : μ 1 ≤ Real.sqrt (2*m) := by
    apply (hμ 1 (by decide) hrank).2
    let S := shortSpan L.toAddSubgroup (Real.sqrt (2*m))
    have h1 : (1 : R) ∈ S := Submodule.subset_span ⟨L.one_mem,unit.le⟩
    have nz : (1 : R) ≠ 0 := by
      intro h
      rw [h,norm_zero] at unit
      have : 0 < Real.sqrt (2*(m : ℝ)) := by positivity
      exact this.ne unit
    have : Nontrivial S := ⟨⟨⟨1,h1⟩,0,fun h => nz (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have small := minimum_of_polarized_order L starClosed hm hcard μ hrank hcap
    unit first (fun k hk lt gap => MinimaRanks.of_closed_balls gap (hμ k hk lt.le).1
      (hμ (k+1) (Nat.succ_pos _) lt).2) embed norm discrete point polar
  have attained := (hμ _ hrank le_rfl).1
  let j : L →+ R := L.subtype.toAddMonoidHom
  have eq : j.range = L.toAddSubgroup := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨E⟩ := finite_coords L.toAddSubgroup (n := finrank ℤ L.toAddSubgroup) rfl
  obtain ⟨b,short,full,ind⟩ := RankTables.short_frame j (μ (finrank ℤ L.toAddSubgroup))
    (r := finrank ℤ L.toAddSubgroup) (by rw [eq]; exact attained)
    E.symm
  exact ⟨b,fun i => (short i).trans small,full,ind⟩

end Q473Plus.Effect.Coleman


