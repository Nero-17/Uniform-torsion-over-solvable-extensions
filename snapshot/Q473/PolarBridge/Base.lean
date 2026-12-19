import Q473.PolarBridge.Marks

/-! The reference lattice in the Euclidean realization of the short space. -/

namespace Q473.PolarBridge

open Q473.Polar

variable {A E : Type*} [NormedRing A] [Algebra ℚ A] [NormedAddCommGroup E]

theorem base_discrete (L : AddSubgroup A) (r : ℝ) (b : (Fin 4 → A) →+ E)
    (hmetric : ∀ v ∈ fourthShort L r, ‖b v‖ ^ 2 = ∑ k, ‖v k‖ ^ 2)
    (hint : ∀ x ∈ L, ∃ k : ℕ, ‖x‖ ^ 2 = (k : ℝ)) :
    DiscreteTopology (realImage b (shortIntegral L r)) := by
  have hsq (x : realImage b (shortIntegral L r)) : ∃ k : ℕ, ‖x‖ ^ 2 = (k : ℝ) := by
    obtain ⟨_, v, hv, rfl⟩ := x
    change ∃ k : ℕ, ‖b v‖ ^ 2 = (k : ℝ)
    rw [hmetric v hv.2]
    have hcoord (j : Fin 4) := hint (v j) (hv.1 j)
    choose n hn using hcoord
    refine ⟨∑ j, n j, ?_⟩
    simp only [hn, Nat.cast_sum]
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  have heq : ({0} : Set (realImage b (shortIntegral L r))) = Metric.ball 0 1 := by
    ext x
    rw [Set.mem_singleton_iff, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro rfl
      simp
    · intro hx
      by_contra h
      obtain ⟨k, hk⟩ := hsq x
      have hpos := norm_pos_iff.mpr h
      have hkpos : 0 < (k : ℝ) := hk ▸ pow_pos hpos 2
      have hk' : 0 < k := by exact_mod_cast hkpos
      have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k from hk')
      nlinarith
  rw [heq]
  exact Metric.isOpen_ball

theorem base_isZLattice [NormedSpace ℝ E] (L : AddSubgroup A) (r : ℝ)
    (b : (Fin 4 → A) →+ E) [DiscreteTopology (realImage b (shortIntegral L r))]
    (hspan : Submodule.span ℝ (b '' (shortIntegral L r : Set (Fin 4 → A))) = ⊤) :
    IsZLattice ℝ (realImage b (shortIntegral L r)) := by
  refine ⟨?_⟩
  exact hspan

/-- The two integral blocks give all four coordinates, without any shear. -/
noncomputable def baseShortPairEquiv (L : AddSubgroup A) (r : ℝ) :
    (↥(shortPair L r) × ↥(shortPair L r)) ≃+ ↥(shortIntegral L r) := by
  let f : (↥(shortPair L r) × ↥(shortPair L r)) →+ ↥(shortIntegral L r) :=
    { toFun := fun x => ⟨pairEquiv A (x.1.val, x.2.val),
        (pairEquiv_mem_fourthLattice L _).mpr
          (AddSubgroup.mem_prod.mpr ⟨x.1.property.1, x.2.property.1⟩),
        (pairEquiv_mem_fourthShort L r _).mpr
          (AddSubgroup.mem_prod.mpr ⟨x.1.property.2, x.2.property.2⟩)⟩
      map_zero' := Subtype.ext (map_zero (pairEquiv A))
      map_add' := fun x y => Subtype.ext
        (map_add (pairEquiv A) (x.1.val, x.2.val) (y.1.val, y.2.val)) }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have hp : (x.1.val, x.2.val) = (y.1.val, y.2.val) :=
      (pairEquiv A).injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
  · rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := (pairEquiv A).surjective v
    obtain ⟨hx, hy⟩ := AddSubgroup.mem_prod.mp ((pairEquiv_mem_fourthLattice L u).mp hv.1)
    obtain ⟨sx, sy⟩ := AddSubgroup.mem_prod.mp ((pairEquiv_mem_fourthShort L r u).mp hv.2)
    exact ⟨(⟨u.1, hx, sx⟩, ⟨u.2, hy, sy⟩), Subtype.ext rfl⟩

theorem base_finrank [NormedSpace ℝ E] [FiniteDimensional ℝ E] {i : ℕ}
    (L : AddSubgroup A) (r : ℝ) (b : (Fin 4 → A) →+ E)
    [DiscreteTopology (realImage b (shortIntegral L r))]
    [IsZLattice ℝ (realImage b (shortIntegral L r))]
    (hb : Set.InjOn b (fourthShort L r : Set (Fin 4 → A)))
    (small : ↥(shortPair L r) ≃+ (Fin (2 * i) → ℤ)) :
    Module.finrank ℝ E = 4 * i := by
  have hinj : Set.InjOn b (shortIntegral L r : Set (Fin 4 → A)) :=
    fun _ hx _ hy => hb hx.2 hy.2
  let e := ((imageEquiv b (shortIntegral L r) hinj).symm.trans
    (baseShortPairEquiv L r).symm).trans (small.prodCongr small)
  rw [← ZLattice.rank ℝ (realImage b (shortIntegral L r)), e.toIntLinearEquiv.finrank_eq,
    Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

end Q473.PolarBridge
