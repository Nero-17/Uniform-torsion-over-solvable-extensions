import Mathlib

namespace CastGrid1623

variable {m r : ℕ}

def integral (A : Fin m → Matrix (Fin r) (Fin r) ℤ)
    (x : Fin m → Fin (r+1)) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j => ∑ k, (x k).val * (A k i j : ℤ)

def rational (A : Fin m → Matrix (Fin r) (Fin r) ℤ)
    (x : Fin m → ℚ) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun i j => ∑ k, x k * (A k i j : ℚ)

theorem values (A : Fin m → Matrix (Fin r) (Fin r) ℤ) :
    {v : ℚ | ∃ x : Fin m → ℚ,
      (∀ k, x k ∈ (Finset.range (r+1)).image (fun n : ℕ => (n : ℚ))) ∧
      (rational A x).det = v} =
    Set.range (fun y : Fin m → Fin (r+1) => ((integral A y).det : ℚ)) := by
  have cast (y : Fin m → Fin (r+1)) :
      ((integral A y).det : ℚ) = (rational A (fun k => (y k).val)).det := by
    change (Int.castRingHom ℚ) (integral A y).det = _
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    change ((∑ k, ((y k).val : ℤ) * A k i j : ℤ) : ℚ) =
      ∑ k, ((y k).val : ℚ) * (A k i j : ℚ)
    push_cast <;> rfl
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    have lift : ∀ k, ∃ a : Fin (r+1), (a.val : ℚ) = x k := by
      intro k
      obtain ⟨n, hn, he⟩ := Finset.mem_image.mp (hx k)
      exact ⟨⟨n, Finset.mem_range.mp hn⟩, he⟩
    choose y hy using lift
    refine ⟨y, (cast y).trans ?_⟩
    rw [show (fun k => ((y k).val : ℚ)) = x from funext hy]
  · rintro ⟨y, rfl⟩
    refine ⟨fun k => (y k).val, ?_, (cast y).symm⟩
    intro k
    exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (y k).isLt, rfl⟩

#print axioms values

end CastGrid1623
