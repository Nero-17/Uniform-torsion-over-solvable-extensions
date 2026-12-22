import Q473Plus.Effect.PatchEquationBind
import Q473Plus.Effect.FractionSubstitution

namespace Q473Plus.Effect.Payload
open Atlas

variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Encodable K]
    {l n : ℕ} (test : Formula K (Fin n) → Bool)
    (X : Fin l → FractionPair K n) (q : Fin l) (p : Formula K (Fin l))

def patchSectionCode : FractionPair K n :=
  FractionPair.mul
    (FractionPair.mul
      (FractionPair.subst (fun i => FractionPair.div test (X i) (X q)) p)
      (FractionPair.pow (X q) (patchDegree p))) (X q)

def patchCutCheck : ℕ × ℕ → Bool :=
  equationCheck test (patchDegree p + 1) X (patchSectionCode test X q p) q

def patchCutCode (hit : ∃ u, patchCutCheck test X q p u = true) :
    Σ d : ℕ, (Fin d → Fin l) → K :=
  equationOutput test (patchDegree p + 1) X (patchSectionCode test X q p) q hit

variable [DecidableEq S] (v : Fin n → S) (hz : ∀ r, test r = true ↔ chartExpression v r = 0)
    (A : J → Subalgebra K S) (h t : J → Sˣ)
    (H : Fin l → S × (∀ j, A j)) (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (hn : (H q).1 ≠ 0) (hx : ∀ i, representsFraction v (X i) (H i).1)

include hz hx in
set_option maxHeartbeats 1600000 in
theorem patchCutCode_correct
    (nz : chartExpression (fun i => (H i).1 / (H q).1) p ≠ 0)
    (reg : ∀ m : ℕ, ∀ y ∈ chartSpace A h t (m,0), y / (H q).1 ^ m ∈
      Algebra.adjoin K (Set.range fun i => (H i).1 / (H q).1)) :
    ∃ hit : ∃ u, patchCutCheck test X q p u = true,
      let out := patchCut A h t H hh q hn p nz reg
      (⟨out.1,out.2.val⟩ : Σ d : ℕ, (Fin d → Fin l) → K) = patchCutCode test X q p hit := by
  let s := patchForm H q p * H q
  have hs := patch_mul A h t (e := 1) (patch_mem A h t H hh q p) (by simpa using hh q)
  have value : s.1 = chartExpression (fun i => (H i).1 / (H q).1) p *
      (H q).1 ^ patchDegree p * (H q).1 := by
    change (AlgHom.fst K S (∀ j, A j)) (patchForm H q p * H q) = _
    rw [map_mul,patch_value H q _ hn] <;> rfl
  have ns : s.1 ≠ 0 := by
    rw [value]
    exact mul_ne_zero (mul_ne_zero nz (pow_ne_zero _ hn)) hn
  have hc : representsFraction v (patchSectionCode test X q p) s.1 := by
    rw [value]
    have ratio (i : Fin l) : representsFraction v (FractionPair.div test (X i) (X q))
        ((H i).1 / (H q).1) := FractionPair.div_rep hz (hx i) (hx q)
    exact FractionPair.mul_rep (FractionPair.mul_rep
      (FractionPair.subst_rep (v := fun i => FractionPair.div test (X i) (X q))
        (y := fun i => (H i).1 / (H q).1) ratio p)
      (FractionPair.pow_rep (hx q) (patchDegree p))) (hx q)
  exact patchEquationBind test X q v hz A h t H hh hn hx s hs ns (reg _ _ (by
    rw [← tuple_generic]
    exact ⟨s,hs,rfl⟩)) (patchDegree p + 1) (patchSectionCode test X q p) rfl hc

end Q473Plus.Effect.Payload

