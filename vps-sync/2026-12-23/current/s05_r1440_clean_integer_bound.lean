import s05_r1440_rank_witness

namespace Q473.CE74.CleanInteger1440
open Matrix

theorem integral_image {p m n r : ℕ} [hp : Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) ℤ)
    (hr : r ≤ (A.map (fun z => (z : ZMod p))).rank) :
    let I := Set.range (fun x : Fin n → ℤ =>
      fun i => ((A *ᵥ x) i : ZMod (p ^ 2)))
    let L := Matrix.toLin' (A.map (fun z => (z : ZMod (p ^ 2))))
    I = (LinearMap.range L : Set (Fin m → ZMod (p ^ 2))) ∧
      p ^ (2 * r) ≤ Nat.card I ∧ ∃ k : ℕ, Nat.card I = p ^ k := by
  classical
  let B := A.map (fun z => (z : ZMod (p ^ 2)))
  let I := Set.range (fun x : Fin n → ℤ =>
    fun i => ((A *ᵥ x) i : ZMod (p ^ 2)))
  let L := Matrix.toLin' B
  have castVec (x : Fin n → ℤ) :
      (fun i => ((A *ᵥ x) i : ZMod (p ^ 2))) =
        L (fun j => (x j : ZMod (p ^ 2))) := by
    funext i
    change ((A *ᵥ x) i : ZMod (p ^ 2)) =
      (B *ᵥ (fun j => (x j : ZMod (p ^ 2)))) i
    simp [B, Matrix.mulVec, dotProduct]
  have image_eq : I = (LinearMap.range L : Set (Fin m → ZMod (p ^ 2))) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, (castVec x).symm⟩
    · rintro ⟨u, rfl⟩
      choose x hx using fun j => ZMod.intCast_surjective (u j)
      exact ⟨x, (castVec x).trans (congrArg L (funext hx))⟩
  refine ⟨image_eq, ?_⟩
  change p ^ (2 * r) ≤ Nat.card I ∧ ∃ k : ℕ, Nat.card I = p ^ k
  rw [image_eq]
  obtain ⟨c, e, hw⟩ := Q473.CE74.Minor1440.rank_witness A hr
  let M := (A.submatrix e c).map (fun z => (z : ZMod (p ^ 2)))
  have unit : IsUnit M.det := hw.2.2.2
  let E : Matrix (Fin n) (Fin r) (ZMod (p ^ 2)) :=
    Matrix.of (fun a j => (Pi.single (c j) 1 : Fin n → ZMod (p ^ 2)) a)
  have entry (i j : Fin r) : (B * E) (e i) j = M i j := by
    change (B *ᵥ Pi.single (c j) (1 : ZMod (p ^ 2))) (e i) = B (e i) (c j)
    exact congrFun (Matrix.mulVec_single_one B (c j)) (e i)
  let F : (Fin r → ZMod (p ^ 2)) → LinearMap.range L :=
    fun x => ⟨L (E *ᵥ x), E *ᵥ x, rfl⟩
  have project (x : Fin r → ZMod (p ^ 2)) :
      (fun i => (F x).val (e i)) = M *ᵥ x := by
    change (fun i => (B *ᵥ (E *ᵥ x)) (e i)) = M *ᵥ x
    rw [Matrix.mulVec_mulVec]
    funext i
    simp only [Matrix.mulVec, dotProduct, entry]
  have inj : Function.Injective F := by
    intro x y hxy
    have h : M *ᵥ x = M *ᵥ y := by rw [← project, ← project, hxy]
    have hh := congrArg (fun z => M⁻¹ *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ unit,
      Matrix.one_mulVec] using hh
  constructor
  · have h := Nat.card_le_card_of_injective F inj
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul] at h
    exact h
  · let H := (LinearMap.range L).toAddSubgroup
    have hd : Nat.card H ∣ Nat.card (Fin m → ZMod (p ^ 2)) :=
      ⟨H.index, H.card_mul_index.symm⟩
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul] at hd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp hd
    exact ⟨k, hk⟩

end Q473.CE74.CleanInteger1440
#print axioms Q473.CE74.CleanInteger1440.integral_image
