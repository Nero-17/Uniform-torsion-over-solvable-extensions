import Mathlib

namespace Q473.Filter1623

def reduction (r D : ℕ) : (Fin r → ℤ) →+ (Fin r → ZMod D) where
  toFun x i := (x i : ZMod D)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

theorem reduction_surjective (r D : ℕ) [NeZero D] :
    Function.Surjective (reduction r D) := by
  intro y
  refine ⟨fun i => ((y i).val : ℤ), ?_⟩
  funext i
  change (((y i).val : ℤ) : ZMod D) = y i
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

def codes (r D : ℕ) [NeZero D] : Finset (Finset (Fin r → ZMod D)) :=
  Finset.univ.powerset.filter fun S =>
    0 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S

theorem mem_codes_iff {r D : ℕ} [NeZero D] (S : Finset (Fin r → ZMod D)) :
    S ∈ codes r D ↔ ∃ H : AddSubgroup (Fin r → ℤ),
      (H : Set (Fin r → ℤ)) = (reduction r D) ⁻¹' (S : Set (Fin r → ZMod D)) := by
  rw [codes, Finset.mem_filter, Finset.mem_powerset, and_iff_right (Finset.subset_univ S)]
  constructor
  · rintro ⟨hz, hd⟩
    have hn (x : Fin r → ZMod D) (hx : x ∈ S) : -x ∈ S := by
      simpa only [zero_sub] using hd 0 hz x hx
    refine ⟨{ carrier := (reduction r D) ⁻¹' (S : Set (Fin r → ZMod D))
              zero_mem' := ?_
              add_mem' := ?_
              neg_mem' := ?_ }, rfl⟩
    · intro x y hx hy
      change reduction r D (x + y) ∈ S
      rw [map_add]
      simpa only [sub_neg_eq_add] using
        hd (reduction r D x) hx (-reduction r D y) (hn _ hy)
    · change reduction r D 0 ∈ S
      rwa [map_zero]
    · intro x hx
      change reduction r D (-x) ∈ S
      rw [map_neg]
      exact hn _ hx
  · rintro ⟨H, hH⟩
    have hm (x : Fin r → ℤ) : x ∈ H ↔ reduction r D x ∈ S := by
      change x ∈ (H : Set (Fin r → ℤ)) ↔ _
      rw [hH, Set.mem_preimage]
      exact Iff.rfl
    constructor
    · simpa only [map_zero] using (hm 0).mp H.zero_mem
    · intro x hx y hy
      obtain ⟨a, rfl⟩ := reduction_surjective r D x
      obtain ⟨b, rfl⟩ := reduction_surjective r D y
      rw [← map_sub]
      exact (hm _).mp (H.sub_mem ((hm a).mpr hx) ((hm b).mpr hy))

end Q473.Filter1623
