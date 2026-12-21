import SandIsogeny05
import CopyReturn24

namespace Q473Plus.Lie.Nearby
open Q473.Limit Q473.Rank Matrix

theorem sand_return30 {p k C : ℕ} [Fact p.Prime]
    {I N σ : Type} [Fintype I] [Fintype N] [Fintype σ]
    (A : σ → Matrix N N ℤ) (S : Set ↥(padicLattice p (I × N)))
    (iso : HasIsogenyData A S k C)
    (w : I × N → ℤ_[p]) (hw : padicLatticeEquiv p (I × N) w ∈ S)
    (i : I × N) (hi : IsUnit (w i)) :
    ∃ (π t : Module.End ℤ_[p] (I × N → ℤ_[p])) (c : I → I → σ → ℤ_[p]),
      (∀ x, t (π x) = (p^k : ℕ) • x) ∧
      (∀ y, π (t y) = (p^k : ℕ) • y) ∧
      (∀ x, ∃ y, t y = integralBlockAction A (RingHom.id ℤ_[p]) c x ∧
        π (integralBlockAction A (RingHom.id ℤ_[p]) c x) = (p^k : ℕ) • y) ∧
      ∃ x, integralBlockAction A (RingHom.id ℤ_[p]) c x =
          (p : ℤ_[p])^(Nat.log p C) • w ∧
        ∀ (F : I → Matrix (I × N) N ℤ_[p]),
          (∑ l, F l *ᵥ (fun a => x (l,a))) =
            integralBlockAction A (RingHom.id ℤ_[p]) c x →
          ∀ l j, (∀ u a, F l i j ∣ F u i a) → F l i j ∣ (p : ℤ_[p])^(Nat.log p C) := by
  obtain ⟨c, upper, lower⟩ := sand_isogeny05 A S iso
  obtain ⟨π,t,α,e,c₀,left,right,order,bound,mark,comp⟩ := iso
  obtain ⟨x,hx⟩ := lower w hw
  refine ⟨π,t,c,left,right,?_,x,hx,?_⟩
  · intro z
    obtain ⟨y,hy⟩ := (mark _).mpr (upper z)
    exact ⟨y,hy,by rw [← hy]; exact right y⟩
  · intro F hF l j least
    exact compressed_least24 (p : ℤ_[p]) (Nat.log p C) F
      (fun u a => x (u,a)) w i hi (hF.trans hx) l j least

end Q473Plus.Lie.Nearby
