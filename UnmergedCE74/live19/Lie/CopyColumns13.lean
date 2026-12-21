import RankImage12
namespace Q473Plus.Lie.Nearby
open Matrix

theorem copied_columns13 {R N B : Type} [CommRing R] (q : R)
    (m D : B → ℕ) (e : (Σ l, Fin (m l) × Fin (D l)) ≃ N)
    (hm : ∀ l, 2 ≤ m l) (Z : Matrix N N R) (w : N → R) (i : N)
    (least : ∀ j, w i ∣ w j)
    (alongCols : ∀ j, ∃ c : R, ∀ r, q ∣ Z r j - c * w r)
    (off : ∀ (l t : B), l ≠ t → ∀ k h u v, Z (e ⟨l,k,u⟩) (e ⟨t,h,v⟩) = 0)
    (cross : ∀ l (k h : Fin (m l)), k ≠ h → ∀ u v, Z (e ⟨l,k,u⟩) (e ⟨l,h,v⟩) = 0)
    (same : ∀ l (k h : Fin (m l)) u v, Z (e ⟨l,k,u⟩) (e ⟨l,k,v⟩) =
      Z (e ⟨l,h,u⟩) (e ⟨l,h,v⟩)) : ∀ r j, q ∣ Z r j := by
  have clearCol (j : N) (hz : Z i j = 0) (r : N) : q ∣ Z r j := by
    obtain ⟨c,hc⟩ := alongCols j
    have hci : q ∣ c * w i := by simpa only [hz, zero_sub, dvd_neg] using hc i
    obtain ⟨a,ha⟩ := least r
    have hcr : q ∣ c * w r := by
      rw [ha, ← mul_assoc]
      exact dvd_mul_of_dvd_left hci a
    simpa only [sub_add_cancel] using dvd_add (hc r) hcr
  intro r j
  obtain ⟨⟨l,k,u⟩,rfl⟩ := e.surjective r
  obtain ⟨⟨t,h,v⟩,rfl⟩ := e.surjective j
  by_cases ht : l = t
  · subst t
    by_cases he : k = h
    · subst h
      obtain ⟨⟨s,b,z⟩,hi⟩ := e.surjective i
      by_cases hs : s = l
      · subst s
        let a : Fin (m l) := if b.val = 0 then ⟨1, hm l⟩ else ⟨0, by have := hm l; omega⟩
        have hba : b ≠ a := by
          intro h
          have ha := congrArg Fin.val h
          unfold a at ha
          split at ha <;> simp only at ha <;> omega
        rw [same l k a u v]
        apply clearCol
        rw [← hi]
        exact cross l b a hba z v
      · apply clearCol
        rw [← hi]
        exact off s l hs b k z v
    · rw [cross l k h he u v]
      exact dvd_zero _
  · rw [off l t ht k h u v]
    exact dvd_zero _

theorem compressed_entry13 {R I J L : Type} [CommRing R] [IsDomain R] [Fintype J] [Fintype L]
    (p : R) (hp : p ≠ 0) (hnu : ¬ IsUnit p) (b : ℕ)
    (F : L → Matrix I J R) (x : L → J → R) (w : I → R) (i : I) (hi : IsUnit (w i))
    (hx : (∑ l, F l *ᵥ x l) = p ^ b • w) : ∃ l j, ¬ p ^ (b+1) ∣ F l i j := by
  by_contra! h
  have hd : p ^ (b+1) ∣ (∑ l, F l *ᵥ x l) i := by
    rw [Finset.sum_apply]
    apply Finset.dvd_sum
    intro l _
    change p ^ (b+1) ∣ ∑ j, F l i j * x l j
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (h l j) _
  rw [hx, Pi.smul_apply, smul_eq_mul, pow_succ] at hd
  obtain ⟨c, hc⟩ := hd
  have he : w i = p * c := mul_left_cancel₀ (pow_ne_zero b hp)
    (hc.trans (mul_assoc (p ^ b) p c))
  rw [he] at hi
  exact hnu (isUnit_of_mul_isUnit_left hi)

end Q473Plus.Lie.Nearby
