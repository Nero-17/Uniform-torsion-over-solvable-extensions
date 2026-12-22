import Mathlib

open PrimeSpectrum
namespace Q473Plus.Cad

theorem stable_basic_open {G R : Type*} [Group G] [Fintype G] [CommRing R]
    [MulSemiringAction G R] (U : Set (PrimeSpectrum R)) (op : IsOpen U)
    (stable : ∀ g : G, ∀ x ∈ U, comap (MulSemiringAction.toRingHom G R g) x ∈ U)
    (x : PrimeSpectrum R) (hx : x ∈ U) :
    ∃ f : R, (∀ g : G, g • f = f) ∧ x ∈ basicOpen f ∧ (basicOpen f : Set _) ⊆ U := by
  classical
  obtain ⟨I,hI⟩ := (isClosed_iff_zeroLocus_ideal _).mp op.isClosed_compl
  let p := fun g : G => comap (MulSemiringAction.toRingHom G R g) x
  have avoid : ¬ (I : Set R) ⊆ ⋃ g ∈ (↑(Finset.univ : Finset G) : Set G),
      ((p g).asIdeal : Set R) := by
    intro h
    obtain ⟨g,_,le⟩ := (Ideal.subset_union_prime (f := fun g => (p g).asIdeal)
      (s := Finset.univ) 1 1 (fun g _ _ _ => (p g).isPrime)).mp h
    have hc : p g ∈ Uᶜ := by
      rw [hI]
      exact le
    exact hc (stable g x hx)
  obtain ⟨a,ha,out⟩ := Set.not_subset.mp avoid
  refine ⟨∏ g : G, g • a, Finset.smul_prod_perm a, ?_, ?_⟩
  · rw [mem_basicOpen]
    intro hm
    obtain ⟨g,hg,mem⟩ := x.isPrime.prod_mem_iff.mp hm
    exact out (Set.mem_biUnion hg (show a ∈ (p g).asIdeal from mem))
  · intro y hy
    by_contra hyU
    have hz : y ∈ Uᶜ := hyU
    rw [hI] at hz
    have ay : a ∈ y.asIdeal := (show I ≤ y.asIdeal from hz) ha
    apply (mem_basicOpen _ _).mp hy
    exact y.isPrime.prod_mem_iff.mpr ⟨1, Finset.mem_univ _, by simpa using ay⟩

end Q473Plus.Cad


