import s05_r1440_rank_witness
import s05_minor_pair_b

namespace Q473.CE74.Minor1440

theorem integral_image {p m n r : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) ℤ)
    (hr : r ≤ (A.map (fun z => (z : ZMod p))).rank) :
    let I := Set.range (fun x : Fin n → ℤ =>
      fun i => ((A.mulVec x i : ℤ) : ZMod (p ^ 2)))
    let L := (A.map (fun z => (z : ZMod (p ^ 2)))).mulVecLin
    I = (LinearMap.range L : Set (Fin m → ZMod (p ^ 2))) ∧
      p ^ (2 * r) ≤ Nat.card I ∧ ∃ k : ℕ, Nat.card I = p ^ k := by
  intro I L
  let B := A.map (fun z => (z : ZMod (p ^ 2)))
  have commute (x : Fin n → ℤ) :
      L (fun j => (x j : ZMod (p ^ 2))) =
        fun i => ((A.mulVec x i : ℤ) : ZMod (p ^ 2)) := by
    funext i
    change B.mulVec (fun j => (x j : ZMod (p ^ 2))) i = _
    simp [B, Matrix.mulVec, dotProduct]
  have hi : I = (LinearMap.range L : Set (Fin m → ZMod (p ^ 2))) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, commute x⟩
    · rintro ⟨u, rfl⟩
      choose x hx using fun j => ZMod.intCast_surjective (u j)
      refine ⟨x, (commute x).symm.trans ?_⟩
      exact congrArg L (funext hx)
  obtain ⟨c, e, hw⟩ := rank_witness A hr
  let v : Fin r → Fin n → ZMod (p ^ 2) := fun j => Pi.single (c j) 1
  have selected : Matrix.of (fun i j => L (v j) (e i)) =
      (A.submatrix e c).map (fun z => (z : ZMod (p ^ 2))) := by
    ext i j
    change B.mulVec (Pi.single (c j) 1) (e i) = B (e i) (c j)
    exact congrFun (Matrix.mulVec_single_one B (c j)) (e i)
  have hu : IsUnit (Matrix.of (fun i j => L (v j) (e i))).det := by
    rw [selected]
    exact hw.2.2.2
  refine ⟨hi, ?_⟩
  rw [hi]
  exact Q473.MinorB.image_size L v e hu

end Q473.CE74.Minor1440
