import IntegralIndex50

namespace Q473Plus.Lie.Grid.Model
variable {p k : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem log_errors66
    (ι : Matrix (Fin k) (Fin k) ℤ_[p] →ₐ[ℤ_[p]] Matrix (Fin k) (Fin k) ℚ_[p])
    (L : Submodule ℚ_[p] (Matrix (Fin k) (Fin k) ℚ_[p]))
    (closed : ∀ x ∈ L, ∀ y ∈ L, x*y-y*x ∈ L)
    (H : Subgroup G) (ℓ : G → Matrix (Fin k) (Fin k) ℤ_[p])
    (logs : ∀ g ∈ H, ι (ℓ g) ∈ L)
    (u v : G) (hu : u ∈ H) (hv : v ∈ H)
    (w : List G) (hw : ∀ g ∈ w, g ∈ H)
    (e : Matrix (Fin k) (Fin k) ℤ_[p])
    (err : e = ℓ (u*v*u⁻¹*v⁻¹) - (ℓ u * ℓ v - ℓ v * ℓ u) ∨
      e = ℓ w.prod - (w.map ℓ).sum) :
    ι e ∈ L ∧
    (∀ n : ℕ, (∃ x, e = (p : ℤ_[p]) ^ n • x) →
      ∃ x ∈ (L.restrictScalars ℤ_[p]).comap ι.toLinearMap, e = (p : ℤ_[p]) ^ n • x) ∧
    ∀ (P : Submodule ℤ_[p] (Matrix (Fin k) (Fin k) ℤ_[p])) (a n : ℕ),
      Nat.card (((L.restrictScalars ℤ_[p]).comap ι.toLinearMap) ⧸
        P.comap ((L.restrictScalars ℤ_[p]).comap ι.toLinearMap).subtype) = p ^ a →
      (∃ x, e = (p : ℤ_[p]) ^ (n+a) • x) →
      ∃ x ∈ P, e = (p : ℤ_[p]) ^ n • x := by
  have he : ι e ∈ L := by
    rcases err with rfl | rfl
    · have hc := H.mul_mem (H.mul_mem (H.mul_mem hu hv) (H.inv_mem hu)) (H.inv_mem hv)
      rw [map_sub, map_sub, map_mul, map_mul]
      exact L.sub_mem (logs _ hc) (closed _ (logs _ hu) _ (logs _ hv))
    · have aux : ∀ t : List G, (∀ g ∈ t, g ∈ H) →
          t.prod ∈ H ∧ ι (t.map ℓ).sum ∈ L := by
        intro t
        induction t with
        | nil => simp
        | cons a t ih =>
          intro ht
          have ha := ht a (by simp)
          obtain ⟨hp, hs⟩ := ih (fun g hg => ht g (List.mem_cons_of_mem _ hg))
          simp only [List.prod_cons, List.map_cons, List.sum_cons, map_add]
          exact ⟨H.mul_mem ha hp, L.add_mem (logs _ ha) hs⟩
      obtain ⟨hp, hs⟩ := aux w hw
      rw [map_sub]
      exact L.sub_mem (logs _ hp) hs
  refine ⟨he, ?_, ?_⟩
  · rintro n ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    rw [hx] at he
    exact integral_saturated50 ι.toLinearMap L x n he
  · intro P a n index deep
    exact integral_index_loss50 ι.toLinearMap L P a n index e he deep

end Q473Plus.Lie.Grid.Model
