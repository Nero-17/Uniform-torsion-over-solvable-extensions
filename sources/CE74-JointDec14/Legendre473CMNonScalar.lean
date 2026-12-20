import Q473.Variety.CM

open CategoryTheory AlgebraicGeometry Q473.Variety

namespace Q473Plus.Lie

theorem legendre473_cm_nonscalar {K : Type} [Field K]
    (B : AbelianVariety K) (h : SimpleCM B) :
    ∃ e : AddMonoid.End (B.sections (CMBasePoint K)),
      RepresentedHom B B (𝟙 _) e ∧
      ∀ n m : ℤ, n ≠ 0 → n • e ≠ m • (1 : AddMonoid.End (B.sections (CMBasePoint K))) := by
  classical
  obtain ⟨⟨hd, _⟩, e, he, _, hlin⟩ := h
  let i : Fin (2 * B.dim) := ⟨0, by omega⟩
  let j : Fin (2 * B.dim) := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro hij
    have := congrArg Fin.val hij
    change (0 : ℕ) = 1 at this
    omega
  by_contra! hall
  obtain ⟨a, b, ha, hab⟩ := hall (e i) (he i)
  obtain ⟨c, d, hc, hcd⟩ := hall (e j) (he j)
  have hb : b ≠ 0 := by
    intro hb
    rw [hb, zero_smul] at hab
    exact ha (linearIndependent_iff'.mp hlin {i} (fun _ => a)
      (by simpa using hab) i (by simp))
  have hrel : (d * a) • e i + (-(b * c)) • e j = 0 := by
    rw [neg_smul, mul_smul, mul_smul, hab, hcd, ← mul_smul, ← mul_smul,
      mul_comm d b, add_neg_cancel]
  have hz := linearIndependent_iff'.mp hlin {i, j}
    (fun k => if k = i then d * a else -(b * c))
    (by simpa [hij, Ne.symm hij] using hrel) j (by simp)
  exact (neg_ne_zero.mpr (mul_ne_zero hb hc)) (by simpa [Ne.symm hij] using hz)

end Q473Plus.Lie
