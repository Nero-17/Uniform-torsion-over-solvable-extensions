import TateNative58Free
import Tate84G7
namespace Q473Plus.TateQuotient48
open Q473Plus.Regular80F7
variable {G k R : Type} [Group G] [Field k] [CommRing R]

theorem chartAt67 (x : PrimeSpectrum (MvPolynomial G k)) (hx : x ∈ freeOpen84 k G) :
    ∃ c : {g : G // g ≠ 1} → G,
      ∀ g, difference84 k G g.val (c g) ∉ x.asIdeal := by
  unfold freeOpen84 at hx
  simp only [Set.mem_iInter, Set.mem_iUnion] at hx
  choose c hc using hx
  exact ⟨c, hc⟩

theorem chartCertificate67 (ρ : G →* (R ≃+* R)) (j : MvPolynomial G k →+* R)
    (action : ∀ g i, ρ g (j (MvPolynomial.X i)) = j (MvPolynomial.X (i * g⁻¹)))
    (c : {g : G // g ≠ 1} → G)
    (unit : ∀ g, IsUnit (j (difference84 k G g.val (c g)))) :
    ∀ g : G, g ≠ 1 → ∃ (n : ℕ) (a b : Fin n → R),
      (∑ i, a i * (ρ g (b i) - b i)) = 1 := by
  intro g hg
  let i := c ⟨g, hg⟩
  have hu : IsUnit (ρ g (j (MvPolynomial.X i)) - j (MvPolynomial.X i)) := by
    rw [action, ← map_sub]
    exact unit ⟨g, hg⟩
  obtain ⟨u, he⟩ := hu
  refine ⟨1, fun _ => ↑(u⁻¹), fun _ => j (MvPolynomial.X i), ?_⟩
  rw [Fin.sum_univ_one]
  change ↑(u⁻¹) * (ρ g (j (MvPolynomial.X i)) - j (MvPolynomial.X i)) = (1 : R)
  rw [← he]
  exact u.inv_mul

theorem chartFree67 (ρ : G →* (R ≃+* R)) (j : MvPolynomial G k →+* R)
    (action : ∀ g i, ρ g (j (MvPolynomial.X i)) = j (MvPolynomial.X (i * g⁻¹)))
    (c : {g : G // g ≠ 1} → G)
    (unit : ∀ g, IsUnit (j (difference84 k G g.val (c g))))
    {Ω : Type} [Field Ω] (x : R →+* Ω) (g : G) (fixed : ∀ b, x (ρ g b) = x b) :
    g = 1 :=
  freeGeometric58 ρ (chartCertificate67 ρ j action c unit) x g fixed

end Q473Plus.TateQuotient48
