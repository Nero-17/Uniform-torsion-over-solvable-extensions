import ThetaFiberChoice99
namespace Cartier473
theorem thetaBase105 {L M L' M' : Type*} [AddCommGroup L] [AddCommGroup M]
    [AddCommGroup L'] [AddCommGroup M']
    (f : L →+ L') (g : M →+ M') (φ : L →+ M) (ψ : L' →+ M')
    (inv : L →+ L) (inv' : L' →+ L')
    (polar : M) (a : L) (ha : inv a = a) (hp : φ a = polar)
    (compat : ∀ t, ψ (f t) = g (φ t)) (symm : ∀ t, inv' (f t) = f (inv t))
    (P : AddSubgroup L') (hker : ψ.ker ≤ P) (hinv : ∀ t ∈ P, inv' t = -t)
    (b : L') (hb : inv' b = b) (hq : ψ b = g polar) (N : ℕ) :
    f ((2 * N) • a) = (2 * N) • b := by
  have hs : inv' (f a) = f a := by rw [symm, ha]
  have he : ψ (f a) = ψ b := by rw [compat, hp, hq]
  rw [map_nsmul]
  exact (thetaKernelJoin99 P ψ hker inv' hinv (f a) b hs hb he).2.2 N
end Cartier473
