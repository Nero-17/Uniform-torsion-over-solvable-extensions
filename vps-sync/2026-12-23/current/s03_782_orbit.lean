import s03_782_blocks
import s03_782_move
import s03_782_conj

namespace Q473.CE74.Orbit782
open Q473.Blocks782

variable {K : Type*} [Field K]

def trans (v : V K) (a : K) : symp K :=
  ⟨Move782.transvection v a, Move782.preserves v a⟩

theorem orbit (v : V K) (hv : v ≠ 0) :
    ∃ g : symp K, g.val Move782.e₁ = v ∧
      ∀ a : K, g * root a * g⁻¹ = trans v a := by
  obtain ⟨u,w,c,d,h⟩ := Move782.move v hv
  let g := trans w d * trans u c
  have he : g.val (1,0,0,0) = v := h
  refine ⟨g, he, ?_⟩
  intro a
  apply Subtype.ext
  apply Equiv.ext
  intro x
  have hc := (Conj782.linear_and_conjugate g.val g.property).2.2 a x
  rw [he] at hc
  exact hc

theorem trans_zero (a : K) : trans 0 a = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change Move782.T 0 a x = x
  simp [Move782.T]

theorem fixed (x : V K) : (∀ v : V K, ∀ a : K, (trans v a).val x = x) ↔ x = 0 := by
  constructor
  · intro h
    have van (v : V K) : Move782.B v x • v = 0 := by
      have hh : x + (1 * Move782.B v x) • v = x := h v 1
      rw [one_mul] at hh
      exact add_left_cancel (hh.trans (add_zero x).symm)
    have h₁ := congrArg (fun z : V K => z.1) (van (1,0,0,0))
    have h₂ := congrArg (fun z : V K => z.2.1) (van (0,1,0,0))
    have h₃ := congrArg (fun z : V K => z.2.2.1) (van (0,0,1,0))
    have h₄ := congrArg (fun z : V K => z.2.2.2) (van (0,0,0,1))
    simp [Move782.B] at h₁ h₂ h₃ h₄
    exact Prod.ext h₃ (Prod.ext h₄ (Prod.ext h₁ h₂))
  · rintro rfl v a
    change Move782.T v a 0 = 0
    simp [Move782.T, Move782.B]

end Q473.CE74.Orbit782
