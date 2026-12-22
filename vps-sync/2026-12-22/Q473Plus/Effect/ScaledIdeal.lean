import Mathlib

namespace Q473Plus.Effect
set_option maxHeartbeats 1000000
variable {A B ι σ : Type*} [CommRing A] [CommRing B]

theorem scaledIdeal (a : ι → B) (u : ι → Bˣ) :
    Ideal.span (Set.range fun i => (u i : B) * a i) = Ideal.span (Set.range a) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h : (u i : B) * a i ∈ Ideal.span (Set.range fun j => (u j : B) * a j) :=
      Ideal.subset_span ⟨i,rfl⟩
    change a i ∈ Ideal.span (Set.range fun j => (u j : B) * a j)
    have h' := Ideal.mul_mem_left _ (↑((u i)⁻¹) : B) h
    rw [← mul_assoc,Units.inv_mul,one_mul] at h'
    exact h'

theorem scaledIdeal_eval (φ : A →+* B) (a : ι → A) (d : A) (hd : IsUnit (φ d)) :
    Ideal.span (Set.range fun i => φ (a i) * (↑(hd.unit⁻¹) : B)) =
      Ideal.span (Set.range fun i => φ (a i)) := by
  simpa only [mul_comm] using scaledIdeal (fun i => φ (a i)) (fun _ => hd.unit⁻¹)

open MvPolynomial

theorem chartIdeal_eval [Algebra A B] (Y : σ → B) (M : ι → MvPolynomial σ A)
    (k : ι) (hk : IsUnit (aeval Y (M k))) :
    Ideal.span (Set.range fun i => aeval Y (M i) * (↑(hk.unit⁻¹) : B)) =
      Ideal.span (Set.range fun i => aeval Y (M i)) := by
  simpa only [mul_comm] using scaledIdeal (fun i => aeval Y (M i)) (fun _ => hk.unit⁻¹)

theorem chartIdeal_div {K : Type*} [Field K] [Algebra A K] (Y : σ → K)
    (M : ι → MvPolynomial σ A) (k : ι) (hk : aeval Y (M k) ≠ 0) :
    Ideal.span (Set.range fun i => aeval Y (M i) / aeval Y (M k)) =
      Ideal.span (Set.range fun i => aeval Y (M i)) := by
  simpa only [div_eq_mul_inv,Units.val_inv_eq_inv_val,IsUnit.unit_spec] using
    chartIdeal_eval Y M k (isUnit_iff_ne_zero.mpr hk)
end Q473Plus.Effect

