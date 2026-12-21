import Q473VolumeAtlasMask

open Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
variable {A I C : Type} [AddCommGroup A] [Module ℂ A]
    {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)] [∀ i, IsDomain (R i)]
    {chart : ∀ i, A →ₗ[ℂ] R i} {x : ∀ i, R i} {m : ℕ}
    (B : BoundaryAtlas chart x m) (tag : I → Option C)

theorem volumeAtlasMaskUnit
    (label : ∀ o, PrimeSpectrum (B.T o) → Option C)
    (left : ∀ o p, B.F o (x (B.left o)) ∈ (p : PrimeSpectrum (B.T o)).asIdeal →
      label o p = tag (B.left o))
    (right : ∀ o p, B.G o (x (B.right o)) ∈ (p : PrimeSpectrum (B.T o)).asIdeal →
      label o p = tag (B.right o))
    (unit : ∀ o, IsUnit (B.u o))
    (o : B.O) (hne : tag (B.left o) ≠ tag (B.right o)) :
    IsUnit (B.F o (x (B.left o))) := by
  apply Ideal.span_singleton_eq_top.mp
  by_contra h
  obtain ⟨P, hP, le⟩ := Ideal.exists_le_maximal _ h
  let p : PrimeSpectrum (B.T o) := ⟨P, hP.isPrime⟩
  have hl : B.F o (x (B.left o)) ∈ p.asIdeal :=
    le (Ideal.subset_span (Set.mem_singleton _))
  apply hne
  refine (left o p hl).symm.trans (right o p ?_)
  rw [B.heq o] at hl
  obtain ⟨u, hu⟩ := unit o
  rw [← hu] at hl
  have hv := p.asIdeal.mul_mem_left (↑(u⁻¹) : B.T o) hl
  have cancel : (↑(u⁻¹) : B.T o) * (↑u : B.T o) = 1 := u.inv_val
  rw [← mul_assoc, cancel, one_mul] at hv
  exact hv

theorem volumeAtlasMaskByPrime
    (label : ∀ o, PrimeSpectrum (B.T o) → Option C)
    (left : ∀ o p, B.F o (x (B.left o)) ∈ (p : PrimeSpectrum (B.T o)).asIdeal →
      label o p = tag (B.left o))
    (right : ∀ o p, B.G o (x (B.right o)) ∈ (p : PrimeSpectrum (B.T o)).asIdeal →
      label o p = tag (B.right o))
    (unit : ∀ o, IsUnit (B.u o)) (c : C) (a : B.sections) :
    (fun j => if tag j = some c then a.val j else 0) ∈ B.sections :=
  volumeAtlasMaskStable B tag (volumeAtlasMaskUnit B tag label left right unit) c a

end Q473Plus.Cad

