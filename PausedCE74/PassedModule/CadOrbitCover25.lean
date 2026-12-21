import CadOrbitProduct25

namespace Q473Plus.Cad
open MvPolynomial

-- CE74 2989. Realize arbitrary primes over the fraction field of their quotient.
theorem regularFree_orbit_cover25 (G K : Type) [Group G] [_root_.Finite G]
    [Field K] [Infinite K] :
    ∃ S : Finset (MvPolynomial G K),
      (∀ P ∈ S, ∀ a : G, rename (fun j : G => a * j) P = P) ∧
      ∀ x : PrimeSpectrum (MvPolynomial G K),
        x ∈ regularFreeSpec25 G K ↔ ∃ P ∈ S, x ∈ PrimeSpectrum.basicOpen P := by
  classical
  letI := Fintype.ofFinite G
  have localCover : ∀ x : ↥(regularFreeSpec25 G K), ∃ P : MvPolynomial G K,
      (∀ a : G, rename (fun j : G => a * j) P = P) ∧
      (PrimeSpectrum.basicOpen P : Set (PrimeSpectrum (MvPolynomial G K))) ⊆
        regularFreeSpec25 G K ∧ x.val ∈ PrimeSpectrum.basicOpen P := by
    intro x
    let I := x.val.asIdeal
    letI : I.IsPrime := x.val.isPrime
    let A := (MvPolynomial G K) ⧸ I
    let L := FractionRing A
    let f : MvPolynomial G K →ₐ[K] L :=
      (IsScalarTower.toAlgHom K A L).comp (Ideal.Quotient.mkₐ K I)
    let v : G → L := fun j => f (X j)
    have he : (aeval v : MvPolynomial G K →ₐ[K] L) = f := by
      ext j
      simp [v]
    have hx : evalPoint25 K v = x.val := by
      apply PrimeSpectrum.ext
      ext q
      change (aeval v : MvPolynomial G K →ₐ[K] L) q = 0 ↔ q ∈ I
      rw [he]
      change algebraMap A L (Ideal.Quotient.mk I q) = 0 ↔ _
      rw [map_eq_zero_iff _ (IsFractionRing.injective A L), Ideal.Quotient.eq_zero_iff_mem]
    have hv := (regularFree_iff_spec25 (K := K) v).mpr (hx.symm ▸ x.property)
    obtain ⟨P, hi, hs, hp⟩ := regularFree_orbit_product25 (K := K) v hv
    refine ⟨P, hi, hs, ?_⟩
    rw [← hx]
    exact hp
  choose P hi hs hp using localCover
  let U := fun x : ↥(regularFreeSpec25 G K) =>
    (fun z : ↥(regularFreeSpec25 G K) => z.val) ⁻¹' (PrimeSpectrum.basicOpen (P x) : Set (PrimeSpectrum (MvPolynomial G K)))
  have op : ∀ x, IsOpen (U x) := fun x =>
    (PrimeSpectrum.basicOpen (P x)).isOpen.preimage continuous_subtype_val
  obtain ⟨T, ht⟩ := isCompact_univ.elim_finite_subcover U op
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hp x⟩)
  refine ⟨T.image P, ?_, ?_⟩
  · intro q hq
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
    exact hi x
  intro x
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ (⟨x,h⟩ : ↥(regularFreeSpec25 G K))))
    obtain ⟨hm, hu⟩ := Set.mem_iUnion.mp hy
    exact ⟨P y, Finset.mem_image_of_mem P hm, hu⟩
  · rintro ⟨q, hq, hx⟩
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq
    exact hs y hx

end Q473Plus.Cad
