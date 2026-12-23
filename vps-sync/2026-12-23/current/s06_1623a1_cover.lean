import Mathlib

namespace Q473.Cover1623

def reduce (r D : ℕ) (x : Fin r → ℤ) : Fin r → ZMod D :=
  fun i => (x i : ZMod D)

theorem recover (r D : ℕ) (H : AddSubgroup (Fin r → ℤ))
    (h : ∀ z : Fin r → ℤ, (fun i => (D : ℤ) * z i) ∈ H) :
    reduce r D ⁻¹' (reduce r D '' (H : Set (Fin r → ℤ))) = (H : Set (Fin r → ℤ)) := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    have hd : ∀ i, (D : ℤ) ∣ x i - y i := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [Int.cast_sub, sub_eq_zero]
      exact (congrFun he i).symm
    choose z hz using hd
    have hx : x - y = fun i => (D : ℤ) * z i := funext hz
    have hm : x - y ∈ H := hx.symm ▸ h z
    change x ∈ H
    simpa only [sub_add_cancel] using H.add_mem hm hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem cover (r D : ℕ) (hD : 0 < D) :
    ∃ L : Finset (Set (Fin r → ℤ)), ∀ H : AddSubgroup (Fin r → ℤ),
      (∀ z : Fin r → ℤ, (fun i => (D : ℤ) * z i) ∈ H) →
      (H : Set (Fin r → ℤ)) ∈ L := by
  classical
  letI : NeZero D := ⟨hD.ne'⟩
  refine ⟨(Finset.univ : Finset (Set (Fin r → ZMod D))).image
    (fun S => reduce r D ⁻¹' S), ?_⟩
  intro H h
  exact Finset.mem_image.mpr ⟨reduce r D '' (H : Set (Fin r → ℤ)),
    Finset.mem_univ _, recover r D H h⟩

end Q473.Cover1623
