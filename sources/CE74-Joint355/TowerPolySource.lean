import TowerHilbertModels

open Filter Module Polynomial
namespace Q473Plus.Cad

abbrev TowerBox (t d L : ℕ) := (Fin t × (Fin d → Fin (L+1))) → ℂ

theorem tower_box_polynomial (t d a b : ℕ) (m : ℕ → ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ᶠ k in atTop,
      (finrank ℂ (TowerBox t d (a * m k + b)) : ℝ) = p.eval (m k : ℝ) := by
  refine ⟨C (t : ℝ) * (C (a : ℝ) * X + C ((b : ℝ) + 1)) ^ d, ?_, ?_⟩
  · have h : (C (a : ℝ) * X + C ((b : ℝ) + 1)).natDegree ≤ 1 := by
      exact natDegree_add_le_of_degree_le
        (by simpa using (natDegree_mul_le (p := C (a : ℝ)) (q := (X : Polynomial ℝ))))
        (by simp)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact (natDegree_pow_le).trans (by simpa [mul_comm] using Nat.mul_le_mul_left d h)
  · refine Eventually.of_forall fun k => ?_
    simp [TowerBox, Module.finrank_pi, Fintype.card_fun, add_assoc]

theorem tower_box_injection {t d L : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ[ℂ] (Fin t → MvPolynomial (Fin d) ℂ)) (hf : Function.Injective f)
    (support : ∀ v i s, (f v i).coeff s ≠ 0 → ∀ j, s j ≤ L) :
    ∃ g : V →ₗ[ℂ] TowerBox t d L, Function.Injective g := by
  classical
  let exponent (u : Fin d → Fin (L+1)) : Fin d →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun j => (u j).val)
  let g : V →ₗ[ℂ] TowerBox t d L :=
    { toFun := fun v z => (f v z.1).coeff (exponent z.2)
      map_add' := by intro v w; funext z; simp
      map_smul' := by intro c v; funext z; simp }
  refine ⟨g, ?_⟩
  intro v w h
  apply hf
  funext i
  ext s
  by_cases hs : ∀ j, s j ≤ L
  · let u : Fin d → Fin (L+1) := fun j => ⟨s j, Nat.lt_succ_of_le (hs j)⟩
    have he : exponent u = s := by ext j; simp [exponent, u]
    have hz := congrFun h (i, u)
    change (f v i).coeff (exponent u) = (f w i).coeff (exponent u) at hz
    rwa [he] at hz
  · exact (not_ne_iff.mp (fun hn => hs (support v i s hn))).trans
      (not_ne_iff.mp (fun hn => hs (support w i s hn))).symm

end Q473Plus.Cad
