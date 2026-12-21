import CopyAlong24
namespace Q473Plus.Lie.Nearby
open Matrix
theorem least_coordinate24 {R J : Type} [CommRing R] [Fintype J]
    (cmp : ∀ a b : R, a ∣ b ∨ b ∣ a) (f : J → R) (j : J) : ∃ u, ∀ r, f u ∣ f r := by
  classical
  have aux (s : Finset J) : ∃ u, ∀ r ∈ s, f u ∣ f r := by
    induction s using Finset.induction_on with
    | empty => exact ⟨j, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨u, hu⟩ := ih
      rcases cmp (f a) (f u) with h | h
      · refine ⟨a, ?_⟩
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact dvd_refl _
        · exact h.trans (hu r hr)
      · refine ⟨u, ?_⟩
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact h
        · exact hu r hr
  obtain ⟨u, hu⟩ := aux Finset.univ
  exact ⟨u, fun r => hu r (Finset.mem_univ r)⟩

theorem copy_minima24 {R I B L : Type} [CommRing R] [Fintype I] [DecidableEq I]
    [Fintype L] [IsDomain R] (cmp : ∀ a b : R, a ∣ b ∨ b ∣ a) (p : R) (hp : p ≠ 0) (hn : ¬ IsUnit p) (δ b k : ℕ) (A C : Matrix I I R)
    (ca : C * A = p^δ • (1 : Matrix I I R))
    (F : L → Matrix I I R) (x : L → I → R) (w : I → R)
    (i : I) (hi : IsUnit (w i)) (hx : (∑ l, F l *ᵥ x l) = p^b • w)
    (along : ∀ l s, ∃ c : R, ∀ r, p^k ∣ F l r s - c * w r)
    (m D : B → ℕ) (e : (Σ t, Fin (m t) × Fin (D t)) ≃ I)
    (hm : ∀ t, 2 ≤ m t) (Z : L → Matrix I I R) (hZ : ∀ l, Z l = A * F l * C)
    (off : ∀ l (s t : B), s ≠ t → ∀ a h v z, Z l (e ⟨s,a,v⟩) (e ⟨t,h,z⟩) = 0)
    (cross : ∀ l t (a h : Fin (m t)), a ≠ h → ∀ v z, Z l (e ⟨t,a,v⟩) (e ⟨t,h,z⟩) = 0)
    (same : ∀ l t (a h : Fin (m t)) v z, Z l (e ⟨t,a,v⟩) (e ⟨t,a,z⟩) =
      Z l (e ⟨t,h,v⟩) (e ⟨t,h,z⟩)) : p^(k+b) ∣ p^(2*δ+2*b) := by
  obtain ⟨l₀, _, _⟩ := compressed_entry13 p hp hn b F x w i hi hx
  obtain ⟨⟨l,j⟩, h⟩ := least_coordinate24 cmp (fun a : L × I => F a.1 i a.2) (l₀,i)
  obtain ⟨u, hu⟩ := least_coordinate24 cmp (A *ᵥ w) i
  have hret := copy_along24 p δ b k A C ca F x w i hi hx l j u (fun t s => h (t,s))
    hu (along l) m D e hm (Z l) (hZ l) (off l) (cross l) (same l)
  rw [show 2*δ+2*b = (2*δ+b)+b by omega, pow_add p k b, pow_add p (2*δ+b) b]
  exact mul_dvd_mul hret (dvd_refl _)
end Q473Plus.Lie.Nearby
