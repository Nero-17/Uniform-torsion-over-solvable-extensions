import RealPrime

open AlgebraicGeometry

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem actual_affine_basic_dense {X : Scheme.{0}} (U : X.affineOpens)
    (s : Γ(X, U.1)) (hs : Function.Injective (fun t => s * t)) :
    Dense {x : ↥(U.1) | x.val ∈ X.basicOpen s} := by
  have hc : {x : Γ(X, U.1) | s * x ∈ (⊥ : Ideal Γ(X, U.1))} =
      ((⊥ : Ideal Γ(X, U.1)) : Set Γ(X, U.1)) := by
    ext x
    change s * x = 0 ↔ x = 0
    exact ⟨fun h => hs (h.trans (mul_zero s).symm), fun h => h ▸ mul_zero s⟩
  have hd : Dense (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum Γ(X, U.1))) :=
    dense_of_all_minimal_points _ fun p hp =>
      chart_avoids_minimal_prime ⊥ s hc p.asIdeal hp
  let e : ↥(U.1) ≃ₜ PrimeSpectrum Γ(X, U.1) := U.2.isoSpec.hom.homeomorph
  intro x
  rw [mem_closure_iff]
  intro V ho hv
  obtain ⟨y, hy, h⟩ := hd.inter_open_nonempty
    (e.symm ⁻¹' V) (ho.preimage e.symm.continuous)
    ⟨e x, by rw [Set.mem_preimage, Homeomorph.symm_apply_apply]; exact hv⟩
  refine ⟨e.symm y, hy, ?_⟩
  change e.symm y ∈ U.1.ι ⁻¹ᵁ X.basicOpen s
  rw [← Scheme.Opens.toSpecΓ_preimage_basicOpen]
  change e (e.symm y) ∈ PrimeSpectrum.basicOpen s
  rw [Homeomorph.apply_symm_apply]
  exact h

end Cartier473
