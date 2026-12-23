import Mathlib

namespace Q473.CE74.Conjugates991
open scoped TensorProduct

variable {k K R : Type*} [Field k] [Field K] [Algebra k K]
  [FiniteDimensional k K] [IsGalois k K] [CommRing R] [Algebra k R]

theorem tensor_invariants [CharZero k] (z : R ⊗[k] K) :
    (∀ σ : K ≃ₐ[k] K,
      Algebra.TensorProduct.map (AlgHom.id k R) σ.toAlgHom z = z) ↔
      ∃ r : R, r ⊗ₜ[k] (1 : K) = z := by
  classical
  constructor
  · intro hz
    let G := K ≃ₐ[k] K
    letI : Fintype G := Fintype.ofFinite G
    have fixed (x : K) : ∃ a : k, algebraMap k K a = ∑ σ : G, σ x := by
      apply IntermediateField.mem_bot.mp
      apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
      intro τ
      rw [map_sum]
      exact Equiv.sum_comp (Equiv.mulLeft (τ : G)) (fun σ : G => σ x)
    have total (y : R ⊗[k] K) : ∃ r : R, r ⊗ₜ[k] (1 : K) =
        ∑ σ : G, Algebra.TensorProduct.map (AlgHom.id k R) σ.toAlgHom y := by
      induction y using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul r x =>
        obtain ⟨a,ha⟩ := fixed x
        refine ⟨a • r, ?_⟩
        simp only [Algebra.TensorProduct.map_tmul]
        change (a • r) ⊗ₜ[k] (1 : K) = ∑ σ : G, r ⊗ₜ[k] (σ x)
        rw [← TensorProduct.tmul_sum, ← ha, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul]
      | add x y hx hy =>
        obtain ⟨r,hr⟩ := hx
        obtain ⟨s,hs⟩ := hy
        refine ⟨r+s, ?_⟩
        simp only [TensorProduct.add_tmul, hr, hs, map_add, Finset.sum_add_distrib]
    obtain ⟨r,hr⟩ := total z
    have hn : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have he : r ⊗ₜ[k] (1 : K) = (Fintype.card G : k) • z := by
      rw [hr]
      simp only [hz, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    refine ⟨(Fintype.card G : k)⁻¹ • r, ?_⟩
    rw [← TensorProduct.smul_tmul', he, inv_smul_smul₀ hn]
  · rintro ⟨r,rfl⟩ σ
    simp [Algebra.TensorProduct.map_tmul]

end Q473.CE74.Conjugates991
