import Mathlib

namespace Q473Plus.Lie.Nearby
open Matrix

private theorem min_entry_on {O A : Type} [CommRing O]
    (total : ∀ x y : O, x ∣ y ∨ y ∣ x) (f : A → O) (s : Finset A)
    (hs : s.Nonempty) : ∃ a ∈ s, ∀ b ∈ s, f a ∣ f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s _ ih =>
    by_cases h : s.Nonempty
    · obtain ⟨b,hb,hmin⟩ := ih h
      rcases total (f a) (f b) with hab | hba
      · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcs
        · exact dvd_refl _
        · exact hab.trans (hmin c hcs)
      · refine ⟨b,Finset.mem_insert_of_mem hb,?_⟩
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcs
        · exact hba
        · exact hmin c hcs
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [he]

/-- A coordinate of the image equals p^b times a unit up to p^n.
The minimum is taken over all blocks, including zero entries. -/
theorem rank_minimum_actual {O I J : Type} [CommRing O] [IsDomain O]
    [Fintype I] [Fintype J] [Nonempty J]
    (total : ∀ x y : O, x ∣ y ∨ y ∣ x)
    (p : O) (hp : p ≠ 0) (hnu : ¬ IsUnit p) (n b : ℕ) (hb : b < n)
    (X : J → Matrix I I O) (i : I) (v : J → I → O)
    (w : O) (hw : IsUnit w) (err : O)
    (image : (∑ l, ∑ k, X l i k * v l k) = p ^ b * w + p ^ n * err)
    :
    ∃ (l : J) (a c : I) (t : O) (Y : Matrix I I O), t ≠ 0 ∧ t ∣ p ^ b ∧
      t * Y a c = t ∧ ∀ r s, t * Y r s = X l r s := by
  classical
  letI : Nonempty I := ⟨i⟩
  obtain ⟨⟨l,a,c⟩,_,hm⟩ := min_entry_on total
    (fun q : J × I × I => X q.1 q.2.1 q.2.2) Finset.univ Finset.univ_nonempty
  have hd : ∀ j r s, X l a c ∣ X j r s :=
    fun j r s => hm (j,r,s) (Finset.mem_univ _)
  have hs : X l a c ∣ ∑ j, ∑ k, X j i k * v j k :=
    Finset.dvd_sum fun j _ => Finset.dvd_sum fun k _ =>
      dvd_mul_of_dvd_left (hd j i k) _
  rw [image] at hs
  have he : p ^ b * w + p ^ n * err =
      p ^ b * (w + p * (p ^ (n-b-1) * err)) := by
    have e : p ^ n = p ^ b * (p * p ^ (n-b-1)) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    rw [e]
    ring
  rw [he] at hs
  have localUnit : ∀ z : O, IsUnit (w + p * z) := by
    intro z
    rcases total (w + p * z) p with h | h
    · have h' := dvd_sub (dvd_refl (w + p * z)) (dvd_mul_of_dvd_left h z)
      rw [add_sub_cancel_right] at h'
      exact isUnit_of_dvd_unit h' hw
    · have h' := dvd_sub h (dvd_mul_right p z)
      rw [add_sub_cancel_right] at h'
      exact (hnu (isUnit_of_dvd_unit h' hw)).elim
  have ht : X l a c ∣ p ^ b := by
    obtain ⟨u,hu⟩ := localUnit (p ^ (n-b-1) * err)
    rw [← hu] at hs
    have h := dvd_mul_of_dvd_left hs (↑(u⁻¹) : O)
    simpa [mul_assoc] using h
  have hn : X l a c ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at ht
    exact pow_ne_zero b hp ht
  choose y hy using fun r s => hd l r s
  exact ⟨l,a,c,X l a c,Matrix.of y,hn,ht,(hy a c).symm,fun r s => (hy r s).symm⟩

end Q473Plus.Lie.Nearby

