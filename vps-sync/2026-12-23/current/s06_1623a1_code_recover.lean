import s06_1623a1_index
import s06_1623a1_coordinates
import s06_1623a1_cover
import s06_1623a1_filter

namespace Q473
open CE74.Coordinates1623 Filter1623

theorem s06_1623a1_code_recover {r B j : ℕ}
    (L M : AddSubgroup (Fin r → ℚ))
    (hL : ∀ x, x ∈ L ↔ ∃ z : Fin r → ℤ, (fun i => (z i : ℚ)) = x)
    (hLM : L ≤ M) (hidx : L.relIndex M = j) (hj : 0 < j) (hle : j ≤ B) :
    ∃ S ∈ @codes r B.factorial ⟨(Nat.factorial_pos B).ne'⟩,
      (M : Set (Fin r → ℚ)) = divide r B.factorial ''
        (reduction r B.factorial ⁻¹' (S : Set (Fin r → ZMod B.factorial))) := by
  classical
  let D := B.factorial
  have hD : 0 < D := Nat.factorial_pos B
  letI : NeZero D := ⟨hD.ne'⟩
  have hb : ∀ z : Fin r → ℤ, (fun i => (z i : ℚ)) ∈ M :=
    fun z => hLM ((hL _).mpr ⟨z, rfl⟩)
  have hd : ∀ x ∈ M, ∀ i, ∃ a : ℤ, (a : ℚ) = D * x i := by
    intro x hx i
    obtain ⟨z, hz⟩ := (hL _).mp (s06_1623a1_index L M hLM hidx hj hle hx).2
    refine ⟨z i, ?_⟩
    simpa only [D, Pi.smul_apply, nsmul_eq_mul] using congrFun hz i
  obtain ⟨hm, he⟩ := CE74.Coordinates1623.recover hD M hb hd
  let H := M.comap (divide r D)
  have hz : ∀ z : Fin r → ℤ, (fun i => (D : ℤ) * z i) ∈ H := by
    intro z
    have eq : (fun i => (D : ℤ) * z i) = D • z := by
      funext i
      rw [Pi.smul_apply, nsmul_eq_mul]
    rw [eq]
    exact hm z
  let T := reduction r D '' (H : Set (Fin r → ℤ))
  let S := T.toFinset
  have hs : (S : Set (Fin r → ZMod D)) = T := Set.coe_toFinset T
  have hp : reduction r D ⁻¹' (S : Set (Fin r → ZMod D)) = (H : Set (Fin r → ℤ)) := by
    rw [hs]
    exact Cover1623.recover r D H hz
  refine ⟨S, (mem_codes_iff S).mpr ⟨H, hp.symm⟩, ?_⟩
  change (M : Set (Fin r → ℚ)) = divide r D '' (reduction r D ⁻¹' (S : Set (Fin r → ZMod D)))
  rw [hp]
  exact congrArg (fun K : AddSubgroup (Fin r → ℚ) => (K : Set (Fin r → ℚ))) he.symm

end Q473
