import SearchDiscCode
import SearchDiscIndex
import SearchDiscPower
import Mathlib.Data.Rat.Floor

namespace Q473Plus.Effect.FiniteProof
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 2000000

def discCodeBound {r : ℕ} (M : Fin r → Matrix (Fin r) (Fin r) ℤ) : ℕ :=
  ⌈|discCode M|⌉₊

theorem natAbs_le_discCodeBound {r : ℕ} (M : Fin r → Matrix (Fin r) (Fin r) ℤ)
    (z : ℤ) (h : |(z : ℚ)| ≤ |discCode M|) : z.natAbs ≤ discCodeBound M := by
  have hv : |(z : ℚ)| ≤ (discCodeBound M : ℚ) := h.trans (Nat.le_ceil _)
  have hz : (z.natAbs : ℚ) = |(z : ℚ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [← hz] at hv
  exact_mod_cast hv

theorem absolutePower_discBound (i : ℕ) (h : absoluteAccept i = true) :
    letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp h).2⟩
    letI := absoluteNumberField i h
    ∀ [DecidableEq (AdjoinRoot (absoluteRational i))]
      (hit : ∀ a b, ∃ n, traceColumnTest (fun k => (absolutePower i h).basis k) a b n = true),
      Module.finrank ℚ (AdjoinRoot (absoluteRational i)) = (absolutePolynomial i).natDegree ∧
      (NumberField.discr (AdjoinRoot (absoluteRational i))).natAbs ≤
        discCodeBound (basisMatrixCode (fun k => (absolutePower i h).basis k) hit) := by
  letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp h).2⟩
  letI := absoluteNumberField i h
  intro _ hit
  refine ⟨(absolutePower i h).finrank.trans (absolutePower_dim i h), ?_⟩
  have hu := absoluteDisc_le_basisDisc (absolutePower i h).basis (absolutePower_integral i h).2
  rw [← discCode_power (absolutePower i h) hit] at hu
  exact natAbs_le_discCodeBound _ _ hu

#print axioms absolutePower_discBound
end Q473Plus.Effect.FiniteProof
