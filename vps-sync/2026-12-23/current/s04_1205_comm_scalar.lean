import s04_1205_1_pair_b

namespace Q473.CE74.Comm1205

variable {A K V : Type} [AddCommGroup A] [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V]

/-- The ordered commutator acts from the rightmost factor first. -/
theorem comm_scalar (j : A → V) (nz : ∀ a, j a ≠ 0)
    (irr : ∀ (ι : Type) [Finite ι] (L : ι → Submodule K V),
      (∀ w ∈ Set.range j, ∃ i, w ∈ L i) → ∃ i, ∀ w ∈ Set.range j, w ∈ L i)
    (span : Submodule.span K (Set.range j) = ⊤)
    (X Y : V ≃ₗ[K] V) (x y : A) (u v : A → Kˣ)
    (hx : ∀ a, X (j a) = (u a : K) • j (a + x))
    (hy : ∀ a, Y (j a) = (v a : K) • j (a + y)) :
    ∃! c : Kˣ, (∀ w, X (Y (X.symm (Y.symm w))) = (c : K) • w) ∧
      ∀ w, X (Y w) = (c : K) • Y (X w) := by
  have same : ∀ w ∈ Set.range j, ∃ r : K, (Y.trans X) w = r • (X.trans Y) w := by
    rintro _ ⟨a, rfl⟩
    let t : K := (u a : K) * (v (a+x) : K)
    have ht : t ≠ 0 := mul_ne_zero (u a).ne_zero (v (a+x)).ne_zero
    refine ⟨((v a : K) * (u (a+y) : K)) / t, ?_⟩
    change X (Y (j a)) = (((v a : K) * (u (a+y) : K)) / t) • Y (X (j a))
    rw [hy a, hx a, map_smul, map_smul, hx (a+y), hy (a+x),
      add_right_comm a y x, smul_smul, smul_smul (u a : K) (v (a+x) : K)]
    rw [smul_smul, div_mul_cancel₀ _ ht]
  have nonzero : ∀ w ∈ Set.range j, w ≠ 0 := by
    rintro _ ⟨a, rfl⟩
    exact nz a
  obtain ⟨c, hc, eq⟩ := Pair1205B.scalar_of_same_action (Set.range j)
    ⟨j 0, 0, rfl⟩ nonzero irr span (Y.trans X) (X.trans Y) same
  change ∀ w, X (Y w) = c • Y (X w) at eq
  have comm (w : V) : X (Y (X.symm (Y.symm w))) = c • w := by
    rw [eq, X.apply_symm_apply, Y.apply_symm_apply]
  refine ⟨Units.mk0 c hc, ⟨comm, eq⟩, ?_⟩
  intro b hb
  apply Units.ext
  change (b : K) = c
  apply sub_eq_zero.mp
  have h : ((b : K) - c) • j 0 = 0 := by
    rw [sub_smul, ← hb.1 (j 0), comm, sub_self]
  exact (smul_eq_zero.mp h).resolve_right (nz 0)

end Q473.CE74.Comm1205
