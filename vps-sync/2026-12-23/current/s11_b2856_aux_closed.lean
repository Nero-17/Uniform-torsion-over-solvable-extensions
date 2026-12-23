import Mathlib

namespace Q473.AuxClosed2856
open MvPolynomial

structure ProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] ProjVariety.isPrime

namespace ProjVariety

variable {k : Type} [Field k] (V : ProjVariety k)

def IsPoint {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

abbrev CoordRing := MvPolynomial (Fin (V.M + 1)) k

abbrev Space := {P : PrimeSpectrum V.CoordRing //
  V.ideal ≤ P.asIdeal ∧
  (∀ p ∈ P.asIdeal, ∀ d, homogeneousComponent d p ∈ P.asIdeal) ∧
  ∃ b, X b ∉ P.asIdeal}

def genericPoint : V.Space :=
  ⟨⟨V.ideal, V.isPrime⟩, le_rfl, V.homogeneous, V.relevant⟩

def locus (f : V.CoordRing) : Set V.Space := {x | f ∈ x.val.asIdeal}

theorem isClosed_locus (f : V.CoordRing) : IsClosed (V.locus f) := by
  have he : V.locus f = (Subtype.val : V.Space → PrimeSpectrum V.CoordRing) ⁻¹'
      PrimeSpectrum.zeroLocus {f} := by
    ext x
    exact ((PrimeSpectrum.mem_zeroLocus x.val {f}).trans Set.singleton_subset_iff).symm
  rw [he]
  exact (PrimeSpectrum.isClosed_zeroLocus _).preimage continuous_subtype_val

theorem closure_genericPoint : closure ({V.genericPoint} : Set V.Space) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  rw [← specializes_iff_mem_closure, subtype_specializes_iff,
    ← PrimeSpectrum.le_iff_specializes, ← PrimeSpectrum.asIdeal_le_asIdeal]
  exact x.property.1

theorem proper_locus (f : V.CoordRing) (hf : f ∉ V.ideal) : V.locus f ≠ Set.univ := by
  intro h
  have hm : V.genericPoint ∈ V.locus f := by rw [h]; exact Set.mem_univ _
  exact hf hm

end ProjVariety
end Q473.AuxClosed2856
