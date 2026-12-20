import QuotIso06

namespace Q473Plus.Lie.Nearby
open Q473.Limit Q473.Rank

theorem quotient_killed_actual12 {p k C : ℕ} [Fact p.Prime]
    {I N σ : Type} [Fintype I] [Fintype N] [Fintype σ]
    (A : σ → Matrix N N ℤ) (S : Set ↥(padicLattice p (I × N)))
    (iso : HasIsogenyData A S k C) :
    ∃ (L : Submodule ℤ_[p] (I × N → ℤ_[p]))
      (F : (I × N → ℤ_[p]) →ₗ[ℤ_[p]] L) (c : I → I → σ → ℤ_[p]),
      (∀ v, v ∈ L ↔ padicLatticeEquiv p (I × N) v ∈ S) ∧
      (∀ x, (F x).val = integralBlockAction A (RingHom.id ℤ_[p]) c x) ∧
      (∀ z : L ⧸ F.range, (p : ℤ_[p])^(Nat.log p C) • z = 0) := by
  obtain ⟨π,t,α,c,_,_,_,mark,comp,upper,lower⟩ := quot_iso_joint06 A S iso
  let L := LinearMap.range t
  let F := (t.comp α).codRestrict L (fun x => (mark _).mpr (by
    rw [LinearMap.comp_apply, ← comp]
    exact upper x))
  refine ⟨L,F,c,mark,fun x => (comp x).symm,?_⟩
  intro z
  obtain ⟨v,rfl⟩ := F.range.mkQ_surjective z
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨x,hx⟩ := lower v.val ((mark _).mp v.property)
  refine ⟨x, Subtype.ext ?_⟩
  exact (comp x).symm.trans hx

#print axioms quotient_killed_actual12
end Q473Plus.Lie.Nearby
