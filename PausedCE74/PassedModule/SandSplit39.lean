import CopyReturn24
import QuotIso06

namespace Q473Plus.Lie.Nearby
open Matrix Q473.Limit Q473.Rank

theorem sand_split39 {p k C : ℕ} [Fact p.Prime]
    {I N σ : Type} [Fintype I] [Fintype N] [Fintype σ]
    [DecidableEq I] [DecidableEq N]
    (A : σ → Matrix N N ℤ) (S : Set ↥(padicLattice p (I × N)))
    (iso : HasIsogenyData A S k C)
    (w : I × N → ℤ_[p]) (hw : padicLatticeEquiv p (I × N) w ∈ S)
    (i : I × N) (hi : IsUnit (w i)) :
    ∃ (π t α : Module.End ℤ_[p] (I × N → ℤ_[p])) (c : I → I → σ → ℤ_[p])
      (F : I → Matrix (I × N) N ℤ_[p]),
      (∀ y, π (t y) = (p : ℤ_[p])^k • y) ∧
      (∀ z, integralBlockAction A (RingHom.id ℤ_[p]) c z = t (α z)) ∧
      (∀ l z a, F l z a = t (α (Pi.single (l,a) 1)) z) ∧
      (∀ l a, padicLatticeEquiv p (I × N) (fun z => F l z a) ∈ S) ∧
      ∃ x : I × N → ℤ_[p],
        (∑ l, F l *ᵥ (fun a => x (l,a))) = (p : ℤ_[p])^(Nat.log p C) • w ∧
        ∀ l j, (∀ u a, F l i j ∣ F u i a) → F l i j ∣ (p : ℤ_[p])^(Nat.log p C) := by
  obtain ⟨π,t,α,c,_,right,_,_,comp,upper,lower⟩ := quot_iso_joint06 A S iso
  obtain ⟨x,hx⟩ := lower w hw
  let F : I → Matrix (I × N) N ℤ_[p] := fun l z a => t (α (Pi.single (l,a) 1)) z
  refine ⟨π,t,α,c,F,right,comp,fun _ _ _ => rfl,?_,x,?_⟩
  · intro l a
    have h := upper (Pi.single (l,a) 1)
    rw [comp] at h
    exact h
  · have hs : (∑ l : I, ∑ a : N, x (l,a) •
        (Pi.single (l,a) (1 : ℤ_[p]) : I × N → ℤ_[p])) = x := by
      funext z
      obtain ⟨u,v⟩ := z
      simp [Finset.sum_apply, Pi.single_apply, Prod.mk.injEq, ite_and]
    have he := congrArg (fun y => t (α y)) hs
    change t (α _) = t (α x) at he
    simp only [map_sum, map_smul] at he
    have hsum : (∑ l, F l *ᵥ (fun a => x (l,a))) =
        (p : ℤ_[p])^(Nat.log p C) • w := by
      refine Eq.trans ?_ (he.trans ((comp x).symm.trans hx))
      funext z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, F, mul_comm]
    exact ⟨hsum,fun l j least => compressed_least24 (p : ℤ_[p]) (Nat.log p C)
      F (fun u a => x (u,a)) w i hi hsum l j least⟩

end Q473Plus.Lie.Nearby
