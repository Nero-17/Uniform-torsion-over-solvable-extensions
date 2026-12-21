import Main08Next

namespace Q473Plus.Main08

variable {S R : Type*} [CommRing S] [CommRing R]

def scaledBracket (σ : R ≃+* R) (q d : R)
    (A B : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) :=
  (q • A).mulVec (semiAction σ (d • B) v) -
    semiAction σ (d • B) ((q • A).mulVec v)

theorem integral_action_witness (ι : S →+* R) (σ : R ≃+* R)
    (fix : ∀ s, σ (ι s) = ι s) (a c p d x y z t : S) (ω : R)
    (hw : σ ω = -ω) (ha : IsUnit (2 * a)) (hc : IsUnit (2 * c)) :
    ∃ i j k l : S, ∀ v : Fin 2 → R,
      let H := traceless (1 : R) 0 0
      let E := traceless (0 : R) 1 0
      let F := traceless (0 : R) 0 1
      let T := scaledBracket σ (ι a + ι (p * c) * ω) (ι d)
      semiAction σ (ι d • (traceless (ι x) (ι y) (ι z) +
        (ι (p * t) * ω) • (1 : Matrix (Fin 2) (Fin 2) R))) v =
        ι i • T H H v + ι j • T H E v + ι k • T H F v + ι l • T E F v := by
  obtain ⟨i,j,k,l,h⟩ := integral_mixed_witness ι a c p d x y z t ω ha hc
  refine ⟨i,j,k,l,?_⟩
  intro v
  have scale (A B : Matrix (Fin 2) (Fin 2) R)
      (hA : ∀ r s, σ (A r s) = A r s) :
      scaledBracket σ (ι a + ι (p * c) * ω) (ι d) A B v =
        semiAction σ (ι d • mixed (ι a) (ι (p * c)) ω A B) v := by
    unfold scaledBracket
    rw [bracket_action σ _ _ _ (fix a) (fix (p * c)) hw A _ hA v]
    have e : mixed (ι a) (ι (p * c)) ω A (ι d • B) =
        ι d • mixed (ι a) (ι (p * c)) ω A B := by
      unfold mixed
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub,
        smul_comm (ι d) (ι a + ι (p * c) * ω),
        smul_comm (ι d) (ι a - ι (p * c) * ω)]
    rw [e]
  have hH : ∀ r s, σ (traceless (1 : R) 0 0 r s) = traceless (1 : R) 0 0 r s := by
    intro r s
    fin_cases r <;> fin_cases s <;> simp [traceless]
  have hE : ∀ r s, σ (traceless (0 : R) 1 0 r s) = traceless (0 : R) 1 0 r s := by
    intro r s
    fin_cases r <;> fin_cases s <;> simp [traceless]
  dsimp only at h ⊢
  rw [h, scale _ _ hH, scale _ _ hH, scale _ _ hH, scale _ _ hE]
  simp only [semiAction, Matrix.add_mulVec, Matrix.smul_mulVec]

end Q473Plus.Main08
