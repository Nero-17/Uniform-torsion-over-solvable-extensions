import TateNative48Quotient
namespace Q473Plus.TateQuotient48
variable {G R Ω : Type} [Group G] [CommRing R] [Field Ω]
    (ρ : G →* (R ≃+* R))
    (unitDiff : ∀ g : G, g ≠ 1 → ∃ (n : ℕ) (a b : Fin n → R),
      (∑ i, a i * (ρ g (b i) - b i)) = 1)

include unitDiff in
theorem freeGeometric58 (x : R →+* Ω) (g : G)
    (fixed : ∀ b : R, x (ρ g b) = x b) : g = 1 := by
  by_contra hg
  obtain ⟨n, a, b, h⟩ := unitDiff g hg
  have e := congrArg (fun z : R => x z) h
  rw [map_sum, map_one] at e
  have hz : (∑ i, x (a i * (ρ g (b i) - b i))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [map_mul, map_sub, fixed, sub_self, mul_zero]
  exact zero_ne_one (hz.symm.trans e)

include unitDiff in
theorem uniqueGeometric58 (x y : R →+* Ω)
    (orbit : ∃ g : G, ∀ b : R, y b = x (ρ g b)) :
    ∃! g : G, ∀ b : R, y b = x (ρ g b) := by
  obtain ⟨g, hg⟩ := orbit
  refine ⟨g, hg, ?_⟩
  intro k hk
  apply mul_inv_eq_one.mp
  apply freeGeometric58 ρ unitDiff x
  intro b
  rw [map_mul]
  change x (ρ k (ρ g⁻¹ b)) = x b
  rw [← hk, hg]
  have he : ρ g (ρ g⁻¹ b) = b := by
    change (ρ g * ρ g⁻¹) b = b
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [he]

end Q473Plus.TateQuotient48
