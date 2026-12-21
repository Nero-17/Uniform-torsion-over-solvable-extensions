import Mathlib

namespace Cartier473
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

theorem kernel_of_chart_lift46 (f : A →+* B) (I : Ideal A) (s : Set A)
    (hs : Ideal.span s = I) (vanish : ∀ x ∈ s, f x = 0)
    (g : B →+* A ⧸ I) (compat : ∀ x, g (f x) = Ideal.Quotient.mk I x) :
    I = RingHom.ker f := by
  apply le_antisymm
  · rw [← hs]
    exact Ideal.span_le.mpr (fun x hx => RingHom.mem_ker.mpr (vanish x hx))
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← compat x, RingHom.mem_ker.mp hx, map_zero]

theorem double_kernel_filtration46 (f : A →+* B) (g : B →+* C)
    (J K : Ideal A) (s t : Set A)
    (hs : Ideal.span s = J) (ht : Ideal.span t = K)
    (vanishJ : ∀ x ∈ s, f x = 0) (vanishK : ∀ x ∈ t, g (f x) = 0)
    (u : B →+* A ⧸ J) (v : C →+* A ⧸ K)
    (hu : ∀ x, u (f x) = Ideal.Quotient.mk J x)
    (hv : ∀ x, v (g (f x)) = Ideal.Quotient.mk K x) :
    J = RingHom.ker f ∧ K = RingHom.ker (g.comp f) ∧
    ∀ n : ℕ, Ideal.map (Ideal.Quotient.mk J) (K ^ n ⊔ J) =
      (Ideal.map (Ideal.Quotient.mk J) K) ^ n := by
  refine ⟨kernel_of_chart_lift46 f J s hs vanishJ u hu,
    kernel_of_chart_lift46 (g.comp f) K t ht vanishK v hv, ?_⟩
  intro n
  have h : Ideal.map (Ideal.Quotient.mk J) J = ⊥ := by
    apply le_bot_iff.mp
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  rw [Ideal.map_sup, h, sup_bot_eq, Ideal.map_pow]

end Cartier473
