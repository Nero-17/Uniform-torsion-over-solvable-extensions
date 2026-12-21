import Mathlib
namespace Cartier473
variable {A B : Type*} [CommRing A] [CommRing B]

theorem restrict_index76 (ρ : A →+* B) (J : Ideal A) (L : Ideal B)
    (hJ : ∀ x ∈ J, ρ x ∈ L) (s : Finset A) (c : A → A) (h : A) (u : B)
    (cert : h - (∑ x ∈ s, c x * x) ∈ J) :
    u * ρ h - (∑ x ∈ s, u * ρ (c x) * ρ x) ∈ L := by
  have hm := L.mul_mem_left u (hJ _ cert)
  simpa only [map_sub, map_sum, map_mul, mul_sub, Finset.mul_sum, mul_assoc] using hm

theorem restrict_merge76 [DecidableEq B] (ρ : A →+* B) (J : Ideal A) (L : Ideal B)
    (hJ : ∀ x ∈ J, ρ x ∈ L) (s : Finset A) (t : Finset B)
    (ht : ∀ x ∈ s, ρ x ∈ t) (c : A → A) (h : A) (u : B)
    (cert : h - (∑ x ∈ s, c x * x) ∈ J) :
    u * ρ h - (∑ y ∈ t, (∑ x ∈ s with ρ x = y, u * ρ (c x)) * y) ∈ L := by
  have e : (∑ y ∈ t, (∑ x ∈ s with ρ x = y, u * ρ (c x)) * y) =
      ∑ x ∈ s, u * ρ (c x) * ρ x := by
    simp only [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x hx => by simp [ht x hx])
  rw [e]
  exact restrict_index76 ρ J L hJ s c h u cert
end Cartier473
