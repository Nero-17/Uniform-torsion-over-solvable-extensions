import FieldFrame09

namespace Q473Plus.Lie.Primes
open Matrix

theorem betti_pair_basis12 {B : Type} [AddCommGroup B] {m n : ℕ}
    (b : Module.Basis (Fin m) ℤ B) (c : Module.Basis (Fin n) ℤ B) :
    b.toMatrix c * c.toMatrix b = 1 ∧ c.toMatrix b * b.toMatrix c = 1 ∧ m = n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  · rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  · simpa using (Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis c)

theorem betti_pair_transfer12 {B J : Type} [AddCommGroup B] [Fintype J]
    {p n : ℕ} [Fact p.Prime] (b c : Module.Basis (Fin n) ℤ B)
    (H : J → Matrix (Fin n) (Fin n) ℤ)
    (E : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    (betti : ∀ s, (Int.castRingHom ℂ).mapMatrix (H s) ∈ E) :
    ∃ (L : Type) (_ : Field L) (f : ℂ →+* L) (j : ℚ_[p] →+* L),
      Function.Injective j ∧
      (∀ a : ℚ, j (algebraMap ℚ ℚ_[p] a) = f (algebraMap ℚ ℂ a)) ∧
      ∀ w : J → ℚ_[p],
        j.mapMatrix ((Int.castRingHom ℚ_[p]).mapMatrix (b.toMatrix c) *
          (∑ s, w s • (Int.castRingHom ℚ_[p]).mapMatrix (c.toMatrix b * H s * b.toMatrix c)) *
          (Int.castRingHom ℚ_[p]).mapMatrix (c.toMatrix b)) ∈
          Submodule.span L (f.mapMatrix '' (E : Set (Matrix (Fin n) (Fin n) ℂ))) :=
  fieldFrame09 (p := p) H (c.toMatrix b) (b.toMatrix c) (betti_pair_basis12 b c).1 E betti

end Q473Plus.Lie.Primes
