import TateNative67Free
namespace Q473Plus.TateQuotient48
open Q473Plus.Regular80F7
variable {G R : Type} [Group G] [Fintype G] [CommRing R] (ρ : G →* (R ≃+* R))

theorem invariantProduct74 (z : R) (s : G) :
    ρ s (∏ t : G, ρ t z) = ∏ t : G, ρ t z := by
  rw [map_prod]
  calc
    _ = ∏ t : G, ρ (s * t) z := by
      apply Finset.prod_congr rfl
      intro t _
      rw [map_mul]
      rfl
    _ = ∏ t : G, ρ t z := Equiv.prod_comp (Equiv.mulLeft s) (fun t => ρ t z)

theorem localUnits74 {I S : Type} [Fintype I] [CommRing S]
    (j : R →+* S) (d : I → R)
    (unit : IsUnit (j (∏ t : G, ρ t (∏ i, d i)))) :
    ∀ i, IsUnit (j (d i)) := by
  classical
  have factor {x y : S} (h : IsUnit (x * y)) : IsUnit x := by
    obtain ⟨u, hu⟩ := h
    have inv : x * (y * ↑(u⁻¹)) = 1 := by
      rw [← mul_assoc, ← hu]
      exact u.mul_inv
    exact ⟨⟨x, y * ↑(u⁻¹), inv, (mul_comm _ _).trans inv⟩, rfl⟩
  rw [map_prod] at unit
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : G))] at unit
  have hu := factor unit
  rw [map_one ρ] at hu
  change IsUnit (j (∏ i, d i)) at hu
  rw [map_prod] at hu
  intro i
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)] at hu
  exact factor hu

end Q473Plus.TateQuotient48
