import Ext25
open scoped Pointwise
open MvPolynomial
namespace Cartier473

theorem doubleKernel30 {σ R : Type*} [CommSemiring R]
    (g k : Finset (MvPolynomial σ R)) (N r s : ℕ)
    (hg : ∀ p ∈ g, ∃ d ≤ r, p.IsHomogeneous d)
    (hk : ∀ p ∈ k, ∃ d ≤ s, p.IsHomogeneous d)
    (L : MvPolynomial σ R) (hl : L.IsHomogeneous 1)
    (j : σ) :
    ∀ p ∈ ((g : Set (MvPolynomial σ R)) ^ (2*N) ∪ (k : Set _) ∪ {L}),
      ∃ d ≤ max 1 (max (2*N*r) s), p.IsHomogeneous d ∧
        (p * X j ^ (max 1 (max (2*N*r) s) - d)).IsHomogeneous
          (max 1 (max (2*N*r) s)) := by
  intro p hp
  have e : ∃ d ≤ max 1 (max (2*N*r) s), p.IsHomogeneous d := by
    rcases hp with (hp | hp) | hp
    · obtain ⟨d, hd, hh⟩ := homogeneousWitness25 (g : Set _) r (2*N)
        (fun a ha => hg a ha) p hp
      exact ⟨d, by omega, hh⟩
    · obtain ⟨d, hd, hh⟩ := hk p hp
      exact ⟨d, by omega, hh⟩
    · have eq : p = L := hp
      subst p
      exact ⟨1, le_max_left _ _, hl⟩
  obtain ⟨d, hd, hh⟩ := e
  refine ⟨d, hd, hh, ?_⟩
  have hx : (X j : MvPolynomial σ R).IsHomogeneous 1 := by apply isHomogeneous_X
  simpa only [mul_one, one_mul, Nat.add_sub_of_le hd] using
    hh.mul (hx.pow (max 1 (max (2*N*r) s) - d))

end Cartier473
