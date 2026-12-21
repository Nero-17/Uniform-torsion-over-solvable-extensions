import Q473VolumeAtlasMaskPrime

open Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

variable {A I C X : Type} [AddCommGroup A] [Module ℂ A]
    {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)] [∀ i, IsDomain (R i)]
    {chart : ∀ i, A →ₗ[ℂ] R i} {x : ∀ i, R i} {m : ℕ}
    (B : BoundaryAtlas chart x m) (tag : I → Option C)

/-- An overlap may have empty spectrum. Both restrictions use the same point
of the ambient space, and a chart labelled none misses the boundary. -/
theorem volumeAtlasMaskFromOverlapPoints
    (point : ∀ i, PrimeSpectrum (R i) → X)
    (agree : ∀ o (p : PrimeSpectrum (B.T o)),
      point (B.left o) (PrimeSpectrum.comap (B.F o) p) =
      point (B.right o) (PrimeSpectrum.comap (B.G o) p))
    (block : X → C)
    (inside : ∀ i (p : PrimeSpectrum (R i)), x i ∈ p.asIdeal →
      ∀ c, tag i = some c → block (point i p) = c)
    (outside : ∀ i, tag i = none → IsUnit (x i))
    (unit : ∀ o, IsUnit (B.u o)) (c : C) (a : B.sections) :
    (fun j => if tag j = some c then a.val j else 0) ∈ B.sections := by
  have localTag : ∀ i (p : PrimeSpectrum (R i)), x i ∈ p.asIdeal →
      some (block (point i p)) = tag i := by
    intro i p hp
    cases h : tag i with
    | none =>
      obtain ⟨u, hu⟩ := outside i h
      rw [← hu] at hp
      have h1 := p.asIdeal.mul_mem_left (↑(u⁻¹) : R i) hp
      have cancel : (↑(u⁻¹) : R i) * (↑u : R i) = 1 := u.inv_val
      rw [cancel] at h1
      exact False.elim (p.isPrime.ne_top (by exact top_unique (by intro z _; simpa using p.asIdeal.mul_mem_left z h1)))
    | some t => exact congrArg some (inside i p hp t h)
  refine volumeAtlasMaskByPrime B tag
    (fun o p => some (block (point (B.left o) (PrimeSpectrum.comap (B.F o) p))))
    ?_ ?_ unit c a
  · intro o p hp
    exact localTag (B.left o) (PrimeSpectrum.comap (B.F o) p) hp
  · intro o p hp
    rw [agree o p]
    exact localTag (B.right o) (PrimeSpectrum.comap (B.G o) p) hp

end Q473Plus.Cad

