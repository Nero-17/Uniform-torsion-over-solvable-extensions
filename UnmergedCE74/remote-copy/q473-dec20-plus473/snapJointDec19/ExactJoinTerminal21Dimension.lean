import ExactJoinTerminal21AffineMaximum

namespace Q473Plus.Lie
open Q473.Main Q473.Variety Q473.ModelBridge

structure Terminal21Coordinates (A : AbelianVariety ℚ) where
  point : AlgebraicClosure ℚ → AlgebraicClosure ℚ → A.Points
  cover : ∀ z : A.Points, z ≠ 0 → ∃ x y : AlgebraicClosure ℚ,
    y^2 = x^3 - 4*x^2 + 3*x ∧ point x y = z
  nonzero : ∀ x y, y^2 = x^3 - 4*x^2 + 3*x → point x y ≠ 0
  neg : ∀ x y, y^2 = x^3 - 4*x^2 + 3*x → point x (-y) = -point x y
  inj : ∀ x y w, y^2 = x^3 - 4*x^2 + 3*x → w^2 = x^3 - 4*x^2 + 3*x →
    point x y = point x w → y = w
  gal : ∀ x y, y^2 = x^3 - 4*x^2 + 3*x → ∀ σ : Gal ℚ,
    let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
    σ • point x y = point (τ x) (τ y)

theorem Terminal21Coordinates.dimension {A : AbelianVariety ℚ}
    (c : Terminal21Coordinates A) (analytic : GeometricUniformisation) : A.dim = 1 := by
  classical
  obtain ⟨ι,e,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 ℚ).1 A
  obtain ⟨hf, hc⟩ := A.division_card_eq ι e 2 (by decide)
  let := hf
  let D := division A.Points 2
  have hn : c.point 0 0 ≠ 0 := c.nonzero 0 0 (by norm_num)
  have hm : c.point 0 0 ∈ D := by
    change (2 : ℕ) • c.point 0 0 = 0
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    simpa only [neg_zero] using c.neg 0 0 (by norm_num)
  let p : ↥D := ⟨c.point 0 0, hm⟩
  have hp : p ≠ 0 := fun he => hn (congrArg Subtype.val he)
  let : Nontrivial ↥D := ⟨p, 0, hp⟩
  have low : 1 < Nat.card ↥D := Finite.one_lt_card
  let S : Finset A.Points := {0,c.point 0 0,c.point 1 0,c.point 3 0}
  have mem (z : ↥D) : z.val ∈ S := by
    by_cases hz : z.val = 0
    · simp [S,hz]
    obtain ⟨x,y,eq,pt⟩ := c.cover z.val hz
    have hh : (2 : ℕ) • c.point x y = 0 := pt.symm ▸ (show (2 : ℕ) • z.val = 0 from z.property)
    rw [two_smul, ← eq_neg_iff_add_eq_zero] at hh
    have hy := c.inj x y (-y) eq (by rw [neg_sq, eq]) (hh.trans (c.neg x y eq).symm)
    have yz : y = 0 := by
      have he : 2 * y = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hy
      exact (mul_eq_zero.mp he).resolve_left (by norm_num)
    subst y
    rw [← pt]
    rcases (terminal19_curve_roots x).mp (by simpa using eq.symm) with rfl | rfl | rfl <;> simp [S]
  let u : ↥D → ↥S := fun z => ⟨z.val, mem z⟩
  have upper : Nat.card ↥D ≤ 4 := by
    refine (Nat.card_le_card_of_injective u (fun _ _ he => Subtype.ext (congrArg (fun z : ↥S => z.val) he))).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    unfold S
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  change Nat.card ↥D = _ at hc
  rw [hc] at low upper
  by_cases hd : A.dim = 0
  · simp [hd] at low
  by_contra h
  have h4 : 4 ≤ 2*A.dim := by omega
  have hh := Nat.pow_le_pow_right (by decide : 0 < 2) h4
  omega

#print axioms Terminal21Coordinates.dimension
end Q473Plus.Lie

