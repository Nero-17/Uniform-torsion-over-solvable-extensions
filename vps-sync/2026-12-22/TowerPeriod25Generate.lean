import TowerPeriod25Reflect

namespace Q473Plus.Cad

private theorem period25_finite_max {F : Type} [Group F] [Finite F]
    (A B : Subgroup F) (h : A < B) :
    ∃ M : Subgroup F, A ≤ M ∧ M < B ∧
      ∀ L : Subgroup F, M ≤ L → L < B → L ≤ M := by
  classical
  letI := Fintype.ofFinite F
  letI := Fintype.ofFinite (Subgroup F)
  let s := Finset.univ.filter (fun L : Subgroup F => A ≤ L ∧ L < B)
  let points := fun L : Subgroup F => Finset.univ.filter (fun x : F => x ∈ L)
  have hs : A ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, h⟩
  obtain ⟨M, hm, best⟩ := Finset.exists_max_image s (fun L => (points L).card) ⟨A,hs⟩
  obtain ⟨am, mb⟩ := (Finset.mem_filter.mp hm).2
  refine ⟨M,am,mb,?_⟩
  intro L ml lb
  have hl : L ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, am.trans ml, lb⟩
  have sub : points M ⊆ points L := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ml (Finset.mem_filter.mp hx).2⟩
  have eq := Finset.eq_of_subset_of_card_le sub (best L hl)
  intro x hx
  have hx' : x ∈ points L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  rw [← eq] at hx'
  exact (Finset.mem_filter.mp hx').2

/-- Pull a maximal proper subgroup of a finite image back to an open
maximal proper subgroup of N. Only J needs to be closed for reflection. -/
theorem period25_generate
    {Δ : Type} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ]
    {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Finite (G n)]
    [∀ n, TopologicalSpace (G n)] [∀ n, DiscreteTopology (G n)]
    (π : ∀ n, G (n+1) →* G n) (q : ∀ n, Δ →* G n)
    (compat : ∀ n g, π n (q (n+1) g) = q n g)
    (cont : ∀ n, Continuous (q n))
    (sep : ∀ x y : Δ, (∀ n, q n x = q n y) → x = y)
    (N : Subgroup Δ) (hN : IsOpen (N : Set Δ)) (n : ℕ) (small : (q n).ker ≤ N)
    (phi : ∀ M : Subgroup Δ, IsOpen (M : Set Δ) → M < N →
      (∀ L : Subgroup Δ, M ≤ L → L < N → L ≤ M) → (q n).ker ≤ M)
    (J : Subgroup Δ) (hJ : IsClosed (J : Set Δ))
    (gen : N ≤ (J ⊓ N) ⊔ (q n).ker) : N ≤ J ⊓ N := by
  refine le_inf ?_ le_rfl
  refine periodReflectLE π q compat (fun i a =>
    (isClosed_singleton (x := a)).preimage (cont i)) sep hJ ?_
  intro i
  by_contra bad
  have proper : J.map (q i) ⊓ N.map (q i) < N.map (q i) :=
    lt_of_le_not_ge inf_le_right (fun h => bad (h.trans inf_le_left))
  obtain ⟨B,hB,ltB,maxB⟩ := period25_finite_max _ _ proper
  let M := N ⊓ B.comap (q i)
  have op : IsOpen (M : Set Δ) :=
    hN.inter ((isOpen_discrete (B : Set (G i))).preimage (cont i))
  have ltM : M < N := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro h
    apply ltB.not_ge
    rintro _ ⟨x,hx,rfl⟩
    exact (h hx).2
  have maxM : ∀ L : Subgroup Δ, M ≤ L → L < N → L ≤ M := by
    intro L ml ln
    have bl : B ≤ L.map (q i) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp (ltB.le hz)
      exact ⟨x, ml ⟨hx,hz⟩, rfl⟩
    have ll : L.map (q i) < N.map (q i) := by
      refine lt_of_le_not_ge (Subgroup.map_mono ln.le) ?_
      intro reverse
      apply ln.not_ge
      intro x hx
      obtain ⟨y,hy,he⟩ := Subgroup.mem_map.mp (reverse ⟨x,hx,rfl⟩)
      have diff : y⁻¹ * x ∈ M := by
        refine ⟨N.mul_mem (N.inv_mem (ln.le hy)) hx, ?_⟩
        change q i (y⁻¹ * x) ∈ B
        rw [map_mul, map_inv, he, inv_mul_cancel]
        exact B.one_mem
      simpa only [mul_inv_cancel_left] using L.mul_mem hy (ml diff)
    intro x hx
    exact ⟨ln.le hx, maxB _ bl ll ⟨x,hx,rfl⟩⟩
  have jm : J ⊓ N ≤ M := by
    intro x hx
    exact ⟨hx.2, hB ⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩⟩
  have km : (q n).ker ≤ M := le_inf small ((phi M op ltM maxM).trans inf_le_right)
  exact ltM.not_ge (gen.trans (sup_le jm km))

end Q473Plus.Cad
