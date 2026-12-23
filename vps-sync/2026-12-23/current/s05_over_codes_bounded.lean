import s06_1623a1_filter
import s05_over_conditional

namespace Q473.Over1506
open Q473.Filter1623

def boundedCodes (n B : ℕ) : Finset (Σ d : ℕ, Finset (Fin n → ZMod d)) :=
  ((Finset.Icc 1 B).filter (fun d => d ^ 2 ≤ B)).sigma fun d =>
    if h : 0 < d then
      letI : NeZero d := ⟨h.ne'⟩
      codes n d
    else ∅

theorem mem_boundedCodes {n B d : ℕ} [NeZero d] (S : Finset (Fin n → ZMod d)) :
    (⟨d, S⟩ : Σ k : ℕ, Finset (Fin n → ZMod k)) ∈ boundedCodes n B ↔
      d ^ 2 ≤ B ∧ S ∈ codes n d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  simp only [boundedCodes, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, dif_pos hd]
  constructor
  · exact fun h => ⟨h.1.2, h.2⟩
  · rintro ⟨hb, hs⟩
    exact ⟨⟨⟨hd, by nlinarith⟩, hb⟩, hs⟩

theorem actual_code {n B : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hd : 1 ≤ M.det.natAbs) (hb : M.det.natAbs ^ 2 ≤ B) :
    ∃ d : ℕ, ∃ S : Finset (Fin n → ZMod d),
      d = M.det.natAbs ∧ (⟨d, S⟩ : Σ k : ℕ, Finset (Fin n → ZMod k)) ∈ boundedCodes n B ∧
      ∀ z, z ∈ numerators M ↔ reduction n d z ∈ S := by
  classical
  let d := M.det.natAbs
  letI : NeZero d := ⟨by change M.det.natAbs ≠ 0; omega⟩
  let H := (numerators M).map (reduceVec d)
  let S := Finset.univ.filter (fun y => y ∈ H)
  have he (z : Fin n → ℤ) : z ∈ numerators M ↔ reduction n d z ∈ S := by
    have hr : z ∈ H.comap (reduceVec d) ↔ z ∈ numerators M :=
      SetLike.ext_iff.mp (recovery M) z
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hr.symm
  refine ⟨d, S, rfl, (mem_boundedCodes S).mpr ⟨hb, ?_⟩, he⟩
  apply (mem_codes_iff S).mpr
  refine ⟨numerators M, ?_⟩
  exact Set.ext he

end Q473.Over1506
