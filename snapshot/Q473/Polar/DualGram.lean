import Q473.Polar.RingTables
import Q473.Polar.GramBound

/-!
# Clearing denominators in the dual lattice

The pairing with each basis vector is integral on the whole ring. Multiplying
the resulting system by the adjugate clears the coordinates, which eliminates
the need for an independent bound on the index.
-/

namespace Q473.Polar

variable {n : ℕ}

/-- An integral right-hand side gives integral coordinates after
multiplication by the absolute determinant. -/
theorem gram_det_clears (gram : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℚ)
    (p : Fin n → ℤ)
    (h : ((Int.castRingHom ℚ).mapMatrix gram).mulVec x = fun i => (p i : ℚ)) :
    gram.det.natAbs • x ∈ integralCoordinates n := by
  have hdet : gram.det • x ∈ integralCoordinates n := by
    refine ⟨gram.adjugate.mulVec p, ?_⟩
    have hmap :
        (fun i => ((gram.adjugate.mulVec p) i : ℚ)) =
          ((Int.castRingHom ℚ).mapMatrix gram.adjugate).mulVec (fun i => (p i : ℚ)) := by
      funext i
      exact (Int.castRingHom ℚ).map_mulVec gram.adjugate p i
    change (fun i => ((gram.adjugate.mulVec p) i : ℚ)) = gram.det • x
    rw [hmap, RingHom.map_adjugate, ← h, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, ← RingHom.map_det]
    exact Int.cast_smul_eq_zsmul ℚ gram.det x
  rcases Int.natAbs_eq gram.det with he | he
  · rw [he, natCast_zsmul] at hdet
    exact hdet
  · rw [he, neg_smul, natCast_zsmul] at hdet
    exact (integralCoordinates n).neg_mem_iff.mp hdet

/-- For a fixed nonsingular integer Gram matrix, only finitely many
overlattices pair integrally with the coordinate basis. -/
theorem finite_dual_gram_lattices (gram : Matrix (Fin n) (Fin n) ℤ) (hdet : gram.det ≠ 0) :
    {M : AddSubgroup (Fin n → ℚ) | integralCoordinates n ≤ M ∧
      ∀ x ∈ M, ∃ p : Fin n → ℤ, ((Int.castRingHom ℚ).mapMatrix gram).mulVec x =
        fun i => (p i : ℚ)}.Finite := by
  haveI : AddGroup.FG (integralCoordinates n) := integralCoordinates_fg n
  haveI : HasUniqueDiv (Fin n → ℚ) := HasUniqueDiv.of_module_rat _
  apply (finite_overlattices_of_nsmul (integralCoordinates n)
    (Int.natAbs_pos.mpr hdet).ne').subset
  rintro M ⟨hM, hpair⟩
  refine ⟨hM, fun x hx => ?_⟩
  obtain ⟨p, hp⟩ := hpair x hx
  exact gram_det_clears gram x p hp

theorem gram_det_clears_basis_coordinates {A : Type*} [Ring A] [Algebra ℚ A]
    (b : Module.Basis (Fin n) ℚ A) (pair : Fin n → A →ₗ[ℚ] ℚ)
    (gram : Matrix (Fin n) (Fin n) ℤ)
    (hgram : ∀ k l, pair k (b l) = (gram k l : ℚ))
    (x : A) (hint : ∀ k, ∃ z : ℤ, pair k x = (z : ℚ)) :
    gram.det.natAbs • b.equivFun x ∈ integralCoordinates n := by
  choose p hp using hint
  apply gram_det_clears gram _ p
  funext k
  change ∑ l, (gram k l : ℚ) * b.equivFun x l = (p k : ℚ)
  conv_rhs => rw [← hp k, ← b.sum_equivFun x, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, hgram, smul_eq_mul, mul_comm]

/-- The ring-finiteness step for fixed rank. The pairings are integral on
each ring and are bounded on the short basis and on products of its elements.
The rings may be noncommutative, and their rational algebras may vary. -/
theorem finite_ring_representatives_of_integral_pairings {ι : Type*}
    (R A : ι → Type*) [∀ i, Ring (R i)] [∀ i, Ring (A i)] [∀ i, Algebra ℚ (A i)]
    (b : ∀ i, Module.Basis (Fin n) ℚ (A i)) (f : ∀ i, R i →+* A i)
    (hinj : ∀ i, Function.Injective (f i)) (hb : ∀ i k, ∃ x, f i x = b i k)
    (pair : ∀ i, Fin n → A i →ₗ[ℚ] ℚ)
    (hint : ∀ i (x : R i) k, ∃ z : ℤ, pair i k (f i x) = (z : ℚ))
    (gram : ι → Matrix (Fin n) (Fin n) ℤ) (triple : ι → Fin n → Fin n → Fin n → ℤ)
    (hgram : ∀ i k l, pair i k (b i l) = (gram i k l : ℚ))
    (htriple : ∀ i j k l, pair i l (b i j * b i k) = (triple i j k l : ℚ))
    (hdet : ∀ i, (gram i).det ≠ 0)
    (gramBound tripleBound : ℤ)
    (hg : ∀ i k l, |gram i k l| ≤ gramBound)
    (ht : ∀ i j k l, |triple i j k l| ≤ tripleBound) :
    ∃ s : Set ι, s.Finite ∧ ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j) := by
  haveI : AddGroup.FG (integralCoordinates n) := integralCoordinates_fg n
  haveI : HasUniqueDiv (Fin n → ℚ) := HasUniqueDiv.of_module_rat _
  obtain ⟨D, hD⟩ := integral_gram_det_bound n gramBound
  let table (i : ι) (j k : Fin n) := (b i).equivFun (b i j * b i k)
  let coordinates (i : ι) := ringCoordinates (b i) (f i)
  let data (i : ι) := (table i, (coordinates i).range)
  have hfin : (data '' Set.univ).Finite := by
    apply ((finite_rational_multiplication_tables n gramBound tripleBound).prod
      (finite_overlattices_of_nsmul (integralCoordinates n) D.factorial_ne_zero)).subset
    rintro _ ⟨i, _, rfl⟩
    refine ⟨⟨gram i, triple i, hdet i, hg i, ht i,
      basis_product_pairings (b i) (pair i) (gram i) (triple i) (hgram i) (htriple i)⟩,
      integralCoordinates_le_range (b i) (f i) (hb i), ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨m, hm⟩ := Nat.dvd_factorial (Int.natAbs_pos.mpr (hdet i)) (hD _ (hg i))
    rw [hm, Nat.mul_comm, mul_smul]
    exact (integralCoordinates n).nsmul_mem
      (gram_det_clears_basis_coordinates (b i) (pair i) (gram i) (hgram i) (f i x) (hint i x)) m
  have hmul (i : ι) (x y : R i) :
      coordinates i (x * y) = tableMul (table i) (coordinates i x) (coordinates i y) := by
    change (b i).equivFun (f i (x * y)) = _
    rw [map_mul]
    exact basis_coordinates_mul (b i) (f i x) (f i y)
  have hc (i : ι) : Function.Injective (coordinates i) :=
    (b i).equivFun.injective.comp (hinj i)
  obtain ⟨s, _, hs, he⟩ := hfin.exists_subset_finite_image_eq (f := data)
    (s := Set.univ) (Set.Subset.refl _)
  refine ⟨s, hs, fun i => ?_⟩
  have hi : data i ∈ data '' s := by
    rw [he]
    exact ⟨i, Set.mem_univ i, rfl⟩
  obtain ⟨j, hj, heq⟩ := hi
  have htable : table j = table i := congrArg Prod.fst heq
  have hr : (coordinates i).range = (coordinates j).range := congrArg Prod.snd heq.symm
  have hmul_j := hmul j
  rw [htable] at hmul_j
  obtain ⟨e, _⟩ := ringEquiv_of_equal_coordinates (table i)
    (coordinates i) (coordinates j) (hc i) (hc j) hr (hmul i) hmul_j
  exact ⟨j, hj, ⟨e⟩⟩

/-- Combine the preceding fixed-rank conclusion over a bounded range
of ranks. Empty rank strata are allowed. -/
theorem finite_ring_representatives_of_bounded_rank {ι : Type*}
    (R : ι → Type*) [∀ i, Ring (R i)] (rank : ι → ℕ) (N : ℕ)
    (hrank : ∀ i, rank i ≤ N)
    (hfixed : ∀ k : Fin (N + 1), ∃ s : Set {i // rank i = k.val},
      s.Finite ∧ ∀ i : {i // rank i = k.val}, ∃ j ∈ s, Nonempty (R i.val ≃+* R j.val)) :
    ∃ s : Set ι, s.Finite ∧ ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j) := by
  choose s hs hcover using hfixed
  refine ⟨⋃ k, Subtype.val '' (s k), Set.finite_iUnion (fun k => (hs k).image _), ?_⟩
  intro i
  let k : Fin (N + 1) := ⟨rank i, Nat.lt_succ_of_le (hrank i)⟩
  obtain ⟨j, hj, e⟩ := hcover k ⟨i, rfl⟩
  exact ⟨j.val, Set.mem_iUnion.mpr ⟨k, j, hj, rfl⟩, e⟩

end Q473.Polar
