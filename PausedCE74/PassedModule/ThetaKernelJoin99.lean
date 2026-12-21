import PolarKernel94
import ThetaDifference94
namespace Cartier473
theorem thetaKernelJoin99 {L M : Type*} [AddCommGroup L] [AddCommGroup M]
    (P : AddSubgroup L) (φ : L →+ M) (hker : φ.ker ≤ P)
    (inv : L →+ L) (hinv : ∀ t ∈ P, inv t = -t)
    (a b : L) (ha : inv a = a) (hb : inv b = b) (he : φ a = φ b) :
    a - b ∈ P ∧ (2 : ℕ) • (a - b) = 0 ∧
      ∀ N : ℕ, (2 * N) • a = (2 * N) • b := by
  have mem := theta_diff_pic94 P φ hker a b he
  exact ⟨mem, (thetaDifference94 P inv hinv a b ha hb mem).2⟩
end Cartier473
