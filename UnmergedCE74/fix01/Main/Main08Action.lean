import Main08

namespace Q473Plus.Main08

variable {R : Type*} [CommRing R]

/-- The action of Bσ in the two coordinates of the quadratic extension. -/
def semiAction (σ : R ≃+* R) (B : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) :=
  B.mulVec (fun i => σ (v i))

theorem bracket_action (σ : R ≃+* R) (a b ω : R)
    (ha : σ a = a) (hb : σ b = b) (hw : σ ω = -ω)
    (A B : Matrix (Fin 2) (Fin 2) R) (hA : ∀ i j, σ (A i j) = A i j)
    (v : Fin 2 → R) :
    ((a + b * ω) • A).mulVec (semiAction σ B v) -
      semiAction σ B (((a + b * ω) • A).mulVec v) =
      semiAction σ (mixed a b ω A B) v := by
  funext i
  fin_cases i <;> simp [semiAction, mixed, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Fin.sum_univ_two, smul_eq_mul, ha, hb, hw, hA]
  <;> ring

theorem bracket_action_traceless (σ : R ≃+* R) (a b ω x y z t u w : R)
    (ha : σ a = a) (hb : σ b = b) (hw : σ ω = -ω)
    (hx : σ x = x) (hy : σ y = y) (hz : σ z = z) (v : Fin 2 → R) :
    let A := traceless x y z
    let B := traceless t u w
    ((a + b * ω) • A).mulVec (semiAction σ B v) -
      semiAction σ B (((a + b * ω) • A).mulVec v) =
      semiAction σ (a • (A * B - B * A) +
        (b * ω * Matrix.trace (A * B)) • (1 : Matrix (Fin 2) (Fin 2) R)) v := by
  have fixed : ∀ i j, σ (traceless x y z i j) = traceless x y z i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [traceless, hx, hy, hz]
  exact (bracket_action σ a b ω ha hb hw _ (traceless t u w) fixed v).trans
    (congrArg (fun M => semiAction σ M v) (mixed_formula a b ω x y z t u w))

theorem bracket_action_omega (σ : R ≃+* R) (a b ω : R)
    (ha : σ a = a) (hb : σ b = b) (hw : σ ω = -ω)
    (A : Matrix (Fin 2) (Fin 2) R) (hA : ∀ i j, σ (A i j) = A i j)
    (v : Fin 2 → R) :
    let B := ω • (1 : Matrix (Fin 2) (Fin 2) R)
    ((a + b * ω) • A).mulVec (semiAction σ B v) -
      semiAction σ B (((a + b * ω) • A).mulVec v) =
      semiAction σ ((2 * b * ω ^ 2) • A) v := by
  exact (bracket_action σ a b ω ha hb hw A (ω • (1 : Matrix (Fin 2) (Fin 2) R)) hA v).trans
    (congrArg (fun M => semiAction σ M v) (mixed_omega a b ω A))

end Q473Plus.Main08

