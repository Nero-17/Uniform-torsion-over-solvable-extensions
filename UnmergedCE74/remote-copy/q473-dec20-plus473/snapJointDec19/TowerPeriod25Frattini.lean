import TowerPeriod25Target

namespace Q473Plus.Cad

/-- The Frattini property is needed only for intersections with closed
competitors. Here it is expressed by generation modulo the small kernel. -/
theorem periodFrattiniIntersection {D F : Type} [Group D] [Group F]
    (q : D →* F) (H J N : Subgroup D) (inside : N ≤ H)
    (small : q.ker ≤ N)
    (frattini : N ≤ (J ⊓ N) ⊔ q.ker → N ≤ J ⊓ N)
    (same : J.map q = H.map q) : J = H := by
  have lift : ∀ x ∈ H, ∃ y ∈ J, y⁻¹ * x ∈ q.ker := by
    intro x hx
    have hm : q x ∈ J.map q := same.symm ▸
      (show q x ∈ H.map q from ⟨x, hx, rfl⟩)
    obtain ⟨y, hy, he⟩ := hm
    exact ⟨y, hy, by change q (y⁻¹ * x) = 1; rw [map_mul, map_inv, he, inv_mul_cancel]⟩
  have full : N ≤ J ⊓ N := by
    apply frattini
    intro x hx
    obtain ⟨y, hy, hk⟩ := lift x (inside hx)
    have hyn : y ∈ N := by
      simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using
        N.mul_mem hx (N.inv_mem (small hk))
    have a : y ∈ (J ⊓ N) ⊔ q.ker :=
      (show J ⊓ N ≤ (J ⊓ N) ⊔ q.ker from le_sup_left) ⟨hy,hyn⟩
    have b : y⁻¹ * x ∈ (J ⊓ N) ⊔ q.ker :=
      (show q.ker ≤ (J ⊓ N) ⊔ q.ker from le_sup_right) hk
    simpa only [mul_inv_cancel_left] using ((J ⊓ N) ⊔ q.ker).mul_mem a b
  apply le_antisymm
  · intro x hx
    have hm : q x ∈ H.map q := by
      rw [← same]
      exact ⟨x,hx,rfl⟩
    obtain ⟨y, hy, he⟩ := hm
    have hk : y⁻¹ * x ∈ q.ker := by
      change q (y⁻¹ * x) = 1
      rw [map_mul, map_inv, he, inv_mul_cancel]
    simpa only [mul_inv_cancel_left] using H.mul_mem hy (inside (small hk))
  · intro x hx
    obtain ⟨y, hy, hk⟩ := lift x hx
    simpa only [mul_inv_cancel_left] using J.mul_mem hy (full (small hk)).1

theorem periodIsolatedAtFrattini {D : Type} [Group D]
    {G : ℕ → Type} [∀ n, Group (G n)]
    (π : ∀ n, G (n+1) →* G n) (q : ∀ n, D →* G n)
    (realize : (∀ n, Subgroup (G n)) → Subgroup D)
    (images : ∀ x ∈ periodLevels π, ∀ n, (realize x).map (q n) = x n)
    (x : ∀ n, Subgroup (G n)) (hx : x ∈ periodLevels π)
    (N : Subgroup D) (inside : N ≤ realize x)
    (n : ℕ) (small : (q n).ker ≤ N)
    (frattini : ∀ y ∈ periodLevels π,
      N ≤ (realize y ⊓ N) ⊔ (q n).ker → N ≤ realize y ⊓ N) :
    ∃ i, ∀ y ∈ periodLevels π, y i = x i → y = x := by
  refine ⟨n, ?_⟩
  intro y hy he
  have eq := periodFrattiniIntersection (q n) (realize x) (realize y) N
    inside small (frattini y hy) (by rw [images y hy, images x hx, he])
  funext i
  exact (images y hy i).symm.trans
    ((congrArg (fun H : Subgroup D => H.map (q i)) eq).trans (images x hx i))

end Q473Plus.Cad
