import SearchExtend19Codes
import SearchExtend19Root

namespace Q473Plus.Effect.FiniteProof.Extend19

variable {K : Type} [Field K]

noncomputable def presentation (c : ℕ → K) : List ℕ → Polynomial K
  | [] => 0
  | i :: is => Polynomial.C (c i) + Polynomial.X * presentation c is

theorem presentation_surjective (c : ℕ → K) (hc : Function.Surjective c)
    (p : Polynomial K) : ∃ xs, presentation c xs = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨xs,rfl⟩ := hp
    obtain ⟨ys,rfl⟩ := hq
    induction xs generalizing ys with
    | nil => exact ⟨ys,by simp [presentation]⟩
    | cons i xs ih =>
      cases ys with
      | nil => exact ⟨i :: xs,by simp [presentation]⟩
      | cons j ys =>
        obtain ⟨k,hk⟩ := hc (c i + c j)
        obtain ⟨zs,hz⟩ := ih ys
        refine ⟨k :: zs,?_⟩
        simp only [presentation, hk, hz, map_add, mul_add]
        ac_rfl
  | monomial n a =>
    obtain ⟨i,hi⟩ := hc a
    obtain ⟨j,hj⟩ := hc 0
    induction n with
    | zero => exact ⟨[i],by simp [presentation,hi,Polynomial.C_mul_X_pow_eq_monomial.symm]⟩
    | succ n ih =>
      obtain ⟨xs,hx⟩ := ih
      refine ⟨j :: xs,?_⟩
      rw [presentation,hj,map_zero,zero_add,hx,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        pow_succ]
      ac_rfl

theorem encodedExtension (c : ℕ → K) (hc : Function.Surjective c)
    (p : Polynomial K) (hp : Irreducible p) :
    ∃ xs, presentation c xs = p ∧
      FiniteDimensional K (AdjoinRoot (presentation c xs)) := by
  obtain ⟨xs,hxs⟩ := presentation_surjective c hc p
  exact ⟨xs,hxs,finitePresentation _ (hxs.symm ▸ hp)⟩

#print axioms encodedExtension
end Q473Plus.Effect.FiniteProof.Extend19
