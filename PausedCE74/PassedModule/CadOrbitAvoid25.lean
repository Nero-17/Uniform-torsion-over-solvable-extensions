import CadFreeLocalEval25
import CadAvoid

namespace Q473Plus.Cad
open MvPolynomial

theorem regularFree_orbit_avoid25 {G K L : Type} [Group G] [_root_.Finite G]
    [Field K] [Infinite K] [Field L] [Algebra K L]
    (v : G → L) (hv : regularFree25 v) :
    ∃ d : MvPolynomial G K,
      (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum (MvPolynomial G K))) ⊆
        regularFreeSpec25 G K ∧ ∀ a : G, aeval (fun j => v (a * j)) d ≠ 0 := by
  classical
  letI := Fintype.ofFinite G
  let I : Submodule K (MvPolynomial G K) :=
    { carrier := {d | ∀ x : PrimeSpectrum (MvPolynomial G K),
        x ∉ regularFreeSpec25 G K → d ∈ x.asIdeal}
      zero_mem' := fun x _ => x.asIdeal.zero_mem
      add_mem' := fun hf hg x hx => x.asIdeal.add_mem (hf x hx) (hg x hx)
      smul_mem' := by
        intro c f hf x hx
        rw [Algebra.smul_def]
        exact x.asIdeal.mul_mem_left _ (hf x hx) }
  let ev : G → (I →ₗ[K] L) := fun a =>
    (aeval (fun j => v (a * j)) : MvPolynomial G K →ₐ[K] L).toLinearMap.comp I.subtype
  have proper : ∀ a ∈ (Finset.univ : Finset G), ∃ d : I, d ∉ (ev a).ker := by
    intro a _
    have ha : regularFree25 (fun j => v (a * j)) := by
      intro g hg
      have eq : a * g * a⁻¹ = 1 := by
        apply hv
        intro j
        simpa only [mul_assoc, mul_inv_cancel_left] using hg (a⁻¹ * j)
      exact mul_left_cancel ((mul_inv_eq_one.mp eq).trans (mul_one a).symm)
    obtain ⟨d,hd,sub,_⟩ := regularFree_local_eval25 (K := K) _ ha
    have hi : d ∈ I := by
      intro x hx
      by_contra hn
      exact hx (sub hn)
    exact ⟨⟨d,hi⟩, hd⟩
  obtain ⟨d,hd⟩ := avoid_finite_subspaces2970 Finset.univ (fun a => (ev a).ker) proper
  refine ⟨d.val, ?_, fun a => hd a (Finset.mem_univ _)⟩
  intro x hx
  by_contra hn
  exact hx (d.property x hn)

end Q473Plus.Cad
