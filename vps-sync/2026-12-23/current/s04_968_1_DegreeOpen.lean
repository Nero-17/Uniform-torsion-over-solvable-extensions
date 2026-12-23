import Mathlib

namespace Q473.DegreeOpen968

open MvPolynomial PrimeSpectrum

variable {R : Type*} [CommRing R] [IsDomain R] {n d : ℕ}

private theorem attain {A : Type*} [CommRing A] (q : MvPolynomial (Fin n) A)
    (h : q.totalDegree = d) (hd : 0 < d) :
    ∃ m ∈ q.support, (m.sum fun _ e => e) = d := by
  have hn : q.support.Nonempty := by
    by_contra he
    have hz := Finset.not_nonempty_iff_eq_empty.mp he
    have h0 : q.totalDegree = 0 := by simp [totalDegree, hz]
    omega
  obtain ⟨m, hm, hm'⟩ := Finset.exists_mem_eq_sup q.support hn
    (fun m => m.sum fun _ e => e)
  exact ⟨m, hm, hm'.symm.trans h⟩

theorem degreeOpen (p : MvPolynomial (Fin n) R) (hp : p.totalDegree = d)
    (hd : 0 < d) :
    let topTerms := p.support.filter (fun m => (m.sum fun _ e => e) = d)
    let locus := {x : PrimeSpectrum R |
      (MvPolynomial.map (algebraMap R x.asIdeal.ResidueField) p).totalDegree = d}
    locus = (⋃ m ∈ topTerms, (basicOpen (p.coeff m) : Set (PrimeSpectrum R))) ∧
      IsOpen locus ∧ (⊥ : PrimeSpectrum R) ∈ locus := by
  classical
  intro topTerms locus
  have heq : locus = ⋃ m ∈ topTerms, (basicOpen (p.coeff m) : Set (PrimeSpectrum R)) := by
    ext x
    let f := algebraMap R x.asIdeal.ResidueField
    change (MvPolynomial.map f p).totalDegree = d ↔ _
    have hs := MvPolynomial.support_map_subset f p
    have hc (m : Fin n →₀ ℕ) :
        m ∈ (MvPolynomial.map f p).support ↔ x ∈ basicOpen (p.coeff m) := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, mem_basicOpen]
      exact not_congr Ideal.algebraMap_residueField_eq_zero
    constructor
    · intro h
      obtain ⟨m, hm, he⟩ := attain _ h hd
      exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_filter.mpr ⟨hs hm, he⟩, (hc m).mp hm⟩
    · intro h
      obtain ⟨m, hm, hx⟩ := Set.mem_iUnion₂.mp h
      apply le_antisymm
      · rw [← hp]
        unfold MvPolynomial.totalDegree
        exact Finset.sup_mono hs
      · exact (Finset.mem_filter.mp hm).2.symm.le.trans
          (MvPolynomial.le_totalDegree ((hc m).mpr hx))
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact isOpen_iUnion fun m => isOpen_iUnion fun _ => (basicOpen (p.coeff m)).isOpen
  · rw [heq]
    obtain ⟨m, hm, he⟩ := attain p hp hd
    refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, he⟩, ?_⟩
    change (⊥ : PrimeSpectrum R) ∈ basicOpen (p.coeff m)
    rw [mem_basicOpen, asIdeal_bot]
    simpa using (MvPolynomial.mem_support_iff.mp hm)

end Q473.DegreeOpen968
