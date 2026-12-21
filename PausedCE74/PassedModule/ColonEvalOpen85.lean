import ColonOpen77

namespace Cartier473

theorem colon_eval_open85 {k σ S T : Type*} [CommRing k] [CommRing S] [CommRing T]
    (c : k →+* S) (x : σ → S) (i : σ) (hi : IsUnit (x i))
    (res : S →+* T) (J : Ideal T) (L F : MvPolynomial σ k)
    (n d : ℕ) (u : Sˣ) (g z : S)
    (hg : x i ^ d * g = (u : S) * MvPolynomial.eval₂Hom c x L)
    (hz : x i ^ n * z = MvPolynomial.eval₂Hom c x F) :
    res g * res z ∈ J ↔
      L * F ∈ Ideal.comap (res.comp (MvPolynomial.eval₂Hom c x)) J := by
  have hx : MvPolynomial.eval₂Hom c x (MvPolynomial.X i) = x i := by
    simp
  exact colon_restrict77 (MvPolynomial.eval₂Hom c x) res J L
    (MvPolynomial.X i) F n d (by rw [hx]; exact hi) u g z
    (by rw [hx]; exact hg) (by rw [hx]; exact hz)

end Cartier473
