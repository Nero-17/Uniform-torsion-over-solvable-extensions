import s06_17351

namespace Q473.Comparison17351
open Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.Variety

variable {g d : ℕ} {i : Member g d} {H : Type} [AddCommGroup H]
    {ρ : MemberOrder i →+* Module.End ℤ H}
    (D : TorusAction i ρ) (p : ℕ) [Fact p.Prime]

theorem tateAction568 :
    ∃ e : (Fin (2*i.variety.dim) → ℤ_[p]) ≃+ tower1735 p i.variety.Points,
      (∀ x n, (e x).val n = points D p n (fun j => PadicInt.toZModPow n (x j))) ∧
      ∀ (f : MemberOrder i) x n,
        (e (((matrixAction ρ D.basis f).map (Int.castRingHom ℤ_[p])).mulVec x)).val n =
          f.val ((e x).val n) := by
  classical
  obtain ⟨E, hE, _, hact⟩ := comparison D p
  let c := ((latticeBasis D).baseChange ℤ_[p]).equivFun
  have red (x : Fin (2*i.variety.dim) → ℤ_[p]) (n : ℕ) :
      red1735 (latticeBasis D) n (c.symm x) =
        (fun j => PadicInt.toZModPow n (x j)) := by
    funext j
    change PadicInt.toZModPow n (c (c.symm x) j) = _
    rw [c.apply_symm_apply]
  refine ⟨c.symm.toAddEquiv.trans E, ?_, ?_⟩
  · intro x n
    change (E (c.symm x)).val n = _
    rw [hE, red]
  · intro f x
    let B := matrixAction ρ D.basis f
    let y := (B.map (Int.castRingHom ℤ_[p])).mulVec x
    change ∀ n, (E (c.symm y)).val n = f.val ((E (c.symm x)).val n)
    apply (hact f (c.symm x) (c.symm y)).mpr
    intro n
    rw [red, red]
    funext j
    simp [y, B, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum]

end Q473.Comparison17351
