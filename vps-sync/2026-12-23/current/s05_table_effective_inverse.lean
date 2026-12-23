import s05_table_image

namespace Q473.Table1506
open Matrix

variable {n : ℕ}

def effectiveInverse (G : Gram n) : Matrix (Fin n) (Fin n) ℚ :=
  ((Matrix.of G).det : ℚ)⁻¹ •
    (Int.castRingHom ℚ).mapMatrix (Matrix.of G).adjugate

def effectiveRecover (p : Gram n × Triple n) : RationalTable n :=
  fun i j => effectiveInverse p.1 *ᵥ (fun k => (p.2 i j k : ℚ))

def effectiveCandidates (n : ℕ) (R S : ℤ) : Finset (RationalTable n) :=
  (tables n R S).image effectiveRecover

theorem effectiveInverse_eq (G : Gram n) (hd : (Matrix.of G).det ≠ 0) :
    effectiveInverse G = ((Int.castRingHom ℚ).mapMatrix (Matrix.of G))⁻¹ := by
  let M := (Int.castRingHom ℚ).mapMatrix (Matrix.of G)
  have detM : M.det = ((Matrix.of G).det : ℚ) := by
    unfold M
    rw [← RingHom.map_det] <;> rfl
  have hn : M.det ≠ 0 := by
    rw [detM]
    exact_mod_cast hd
  have form : effectiveInverse G = M.det⁻¹ • M.adjugate := by
    unfold effectiveInverse
    rw [RingHom.map_adjugate, detM] <;> rfl
  have left : effectiveInverse G * M = 1 := by
    rw [form, smul_mul_assoc, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hn, one_smul]
  calc
    effectiveInverse G = effectiveInverse G * M * M⁻¹ :=
      (M.mul_nonsing_inv_cancel_right _ (isUnit_iff_ne_zero.mpr hn)).symm
    _ = M⁻¹ := by rw [left, one_mul]

theorem effectiveRecover_eq {R S : ℤ} (p : Gram n × Triple n)
    (hp : p ∈ tables n R S) : effectiveRecover p = recoverTable p := by
  obtain ⟨G,T⟩ := p
  have hd := ((mem_tables R S G T).mp hp).1.2
  funext i j
  change effectiveInverse G *ᵥ (fun k => (T i j k : ℚ)) = _
  rw [effectiveInverse_eq G hd] <;> rfl

theorem effectiveCandidates_eq (n : ℕ) (R S : ℤ) :
    effectiveCandidates n R S = candidates n R S := by
  ext b
  unfold effectiveCandidates candidates
  rw [Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,(effectiveRecover_eq p hp).symm⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,effectiveRecover_eq p hp⟩

end Q473.Table1506
