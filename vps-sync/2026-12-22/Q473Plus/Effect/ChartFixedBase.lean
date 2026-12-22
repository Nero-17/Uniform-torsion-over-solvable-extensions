import Mathlib

namespace Q473Plus.Effect.Atlas.Query
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

set_option maxHeartbeats 2000000 in
theorem chart_extend_aut (A : Subalgebra k Ω) (e : A ≃ₐ[k] A) :
    ∃ σ : Ω ≃ₐ[k] Ω, ∀ a : A, σ a.val = (e a).val := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A Ω
  let T := Algebra.adjoin A (Set.range ((↑) : s → Ω))
  letI : IsAlgClosure T Ω :=
    IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let E : T ≃+* T := (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (MvPolynomial.mapEquiv s e.toRingEquiv)).trans hs.1.aevalEquiv.toRingEquiv
  have he (a : A) : E (algebraMap A T a) = algebraMap A T (e a) := by
    change hs.1.aevalEquiv (MvPolynomial.mapEquiv s e.toRingEquiv
      (hs.1.aevalEquiv.symm (algebraMap A T a))) = _
    rw [AlgEquiv.commutes]
    change hs.1.aevalEquiv (MvPolynomial.mapEquiv s e.toRingEquiv
      (MvPolynomial.C a)) = _
    rw [MvPolynomial.mapEquiv_apply,MvPolynomial.map_C]
    exact hs.1.aevalEquiv.commutes (e a)
  let g := IsAlgClosure.equivOfEquiv Ω Ω E
  have hg (a : A) : g a.val = (e a).val := by
    change IsAlgClosure.equivOfEquiv Ω Ω E (algebraMap T Ω (algebraMap A T a)) = _
    rw [IsAlgClosure.equivOfEquiv_algebraMap, he]
    rfl
  have hc (b : k) : g (algebraMap k Ω b) = algebraMap k Ω b := by
    have h := hg (algebraMap k A b)
    rw [e.commutes] at h
    exact h
  exact ⟨{ g with commutes' := hc },hg⟩

open Polynomial in
set_option maxHeartbeats 2000000 in
theorem chart_fixed_base [CharZero Ω] (x : Ω)
    (fixed : ∀ σ : Ω ≃ₐ[k] Ω, σ x = x) : ∃ y, algebraMap k Ω y = x := by
  classical
  by_cases hx : IsAlgebraic k x
  · letI : CharZero k := by
      constructor
      intro m n h
      have hh := congrArg (algebraMap k Ω) h
      simpa using hh
    let F := algebraicClosure k Ω
    let z : F := ⟨x,mem_algebraicClosure_iff.mpr hx⟩
    have hz (τ : F ≃ₐ[k] F) : τ z = z := by
      obtain ⟨σ,hσ⟩ := chart_extend_aut F.toSubalgebra τ
      exact Subtype.ext ((hσ z).symm.trans (fixed σ))
    haveI : IsGalois k F := { }
    obtain ⟨y,hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) z).mpr hz
    exact ⟨y,congrArg (fun u : F => u.val) hy⟩
  · let p : Polynomial k →ₐ[k] Ω := aeval x
    have hi : Function.Injective p := by
      intro u v h
      by_contra hn
      exact hx ⟨u-v,sub_ne_zero.mpr hn,show p (u-v) = 0 by rw [map_sub,h,sub_self]⟩
    let α := AlgEquiv.ofInjective p hi
    let t : Polynomial k ≃ₐ[k] Polynomial k :=
      algEquivOfCompEqX (X+1) (X-1) (by simp) (by simp)
    obtain ⟨σ,hσ⟩ := chart_extend_aut p.range ((α.symm.trans t).trans α)
    have h := hσ (α X)
    change σ (p X) = (α (t (α.symm (α X)))).val at h
    rw [α.symm_apply_apply] at h
    change σ (p X) = p (t X) at h
    simp [p,t,fixed σ] at h

end Q473Plus.Effect.Atlas.Query


