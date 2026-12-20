import Mathlib

namespace Q473Plus.Cad

/- The regularity condition below specializes the arithmetic input of
AndrewVSutherland/alpoge-anon-claude, statements/BombieriLangConjecture.lean
lines 67–88, to forms generated on affine charts. -/
open MvPolynomial

variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F]

noncomputable def cadWedge (n : ℕ) (z : Fin n → F) : ⋀[F]^n (Ω[F⁄k]) :=
  exteriorPower.ιMulti F n fun i => KaehlerDifferential.D k F (z i)

abbrev CadForm (F : Type) [Field F] [Algebra k F] (n m : ℕ) :=
  TensorPower F m (⋀[F]^n (Ω[F⁄k]))

noncomputable def cadPure {n m : ℕ} (z : Fin m → Fin n → F) : CadForm k F n m :=
  PiTensorProduct.tprod F fun e => cadWedge k n (z e)

theorem cad_independent_of_frame {n m : ℕ}
    (v : CadForm k F n m) (hv : v ≠ 0)
    (c : Fin (n + 1) → F) (hc : c 0 ≠ 0)
    (h : AlgebraicIndependent k (fun i : Fin n => c i.succ / c 0)) :
    c 0 • v ≠ 0 ∧ ∃ g : Fin n → F, AlgebraicIndependent k g ∧
      ∀ i, c i.succ • v = g i • (c 0 • v) := by
  refine ⟨smul_ne_zero hc hv, _, h, ?_⟩
  intro i
  rw [← mul_smul, div_mul_cancel₀ _ hc]

theorem cad_regular_at_valuation {n m : ℕ} (ω : CadForm k F n m)
    (O : ValuationSubring F) (R : Subring F) (h : ∀ x ∈ R, x ∈ O)
    (t : ℕ) (a : Fin t → R) (z : Fin t → Fin m → Fin n → R)
    (hs : ω = ∑ j, (a j).val • cadPure k (fun u i => (z j u i).val)) :
    ∃ (r : ℕ) (c : Fin r → F) (w : Fin r → Fin m → Fin n → F),
      (∀ j, c j ∈ O) ∧ (∀ j u i, w j u i ∈ O) ∧
        ω = ∑ j, c j • cadPure k (w j) := by
  exact ⟨t, fun j => (a j).val, fun j u i => (z j u i).val,
    fun j => h _ (a j).property, fun j u i => h _ (z j u i).property, hs⟩

end Q473Plus.Cad
