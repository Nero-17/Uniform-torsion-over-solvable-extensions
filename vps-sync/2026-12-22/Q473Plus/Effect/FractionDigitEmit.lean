import Q473Plus.Effect.FractionEmit
import Q473Plus.Effect.FractionGate
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas
variable {K L S J : Type} [Field K] [Field L] [NumberField L] [Field S] [Algebra L S]
  [DecidableEq L] [DecidableEq S] [Encodable K] [Encodable L] [Fintype J] [Encodable J] [DecidableEq J]
  [DecidableEq K] {a : Ranked K} {n m d p l q z r : ℕ}
  (C : SeedAtlas a n)
  (test : Formula L (Fin r) → Bool) (G : J → Fin d → FractionPair L r)
  (X : Fin l → FractionPair L r) (U : Fin q → FractionPair L r) (i : J)

def fractionDigitHit : Prop :=
  ∀ (b c : ℕ) (s : ℕ × (J → ℕ)) (W : J → ℕ × (J → ℕ)),
    fractionEmitHit test (G i) X (fun k => chartEnumCode (G i) ((W k).2 i)) U
      (chartEnumCode (G i) (s.2 i)) b c

variable (eqs : List (Formula L (Fin d))) (α : L) (field : Coeff) (hf : Represents field α)
    (M : Fin z → Matrix (Fin z) (Fin z) ℤ)
    (E : List (Formula K (Fin m))) (ok : HasPresentation E)
    (coeff : L → Formula K (Fin m)) (vars : Fin p → Formula K (Fin m))
    (edge : Fin C.m → Formula K (Fin m))
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 2200000

def fractionDigitEmit (hit : fractionDigitHit test G X U i) : DigitEmit L J l d p :=
  fun _ b c s W _ V => fractionEmit C test (G i) X (fun k => chartEnumCode (G i) ((W k).2 i))
    U (chartEnumCode (G i) (s.2 i)) eqs α field hf M E ok coeff vars edge (b:=b) (c:=c) V (hit b c s W)

variable (v : Fin r → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra L S) (H : Fin l → S × (∀ j, A j))
    (y : ∀ j, Fin d → A j) (span : Algebra.adjoin L (Set.range (y i)) = ⊤)
    (u : Fin q → A i)
    (hg : ∀ k, representsFraction v (G i k) (y i k : S))
    (hx : ∀ k, representsFraction v (X k) ((H k).2 i : S))
    (hu : ∀ k, representsFraction v (U k) (u k : S))

omit [NumberField L] [DecidableEq L] [Fintype J] [Encodable J] [DecidableEq J] in
include hz span hg hx hu in
theorem fractionDigitHit_of_coordinates : fractionDigitHit test G X U i := by
  intro b c s W
  have h := chartEnumCode_correct v (A i) (y i) (G i) hg
  obtain ⟨hit,_⟩ := heightRecipeCode_correct test (G i) X
    (fun k => chartEnumCode (G i) ((W k).2 i)) v hz A H
    (fun k => readTuple test (W k) v A y) b c i (y i) span hg hx (fun k => h ((W k).2 i))
  exact ⟨⟨hit,fun j => (localFormulaCode_correct test (G i) (U j) v hz (A i) (y i) span
    (u j) hg (hu j)).choose⟩,(localFormulaCode_correct test (G i) _ v hz (A i) (y i) span
      _ hg (h (s.2 i))).choose⟩

include hz hg hx hu in
theorem fractionDigitEmit_eq (hit : fractionDigitHit test G X U i) :
    ∀ e b c s W inv V,
      fractionDigitEmit C test G X U i eqs α field hf M E ok coeff vars edge hit e b c s W inv V =
      syntaxEmit C A H i (y i) span eqs α field hf u M E ok coeff vars edge
        ⟨e,b,c,readTuple test s v A y,fun k => readTuple test (W k) v A y,
          fun k => chartEnum (K:=L) (y k) (inv k),V⟩ := by
  intro e b c s W inv V
  have h := chartEnumCode_correct v (A i) (y i) (G i) hg
  obtain ⟨_,eq⟩ := fractionEmit_eq C test (G i) X (fun k => chartEnumCode (G i) ((W k).2 i))
    U (chartEnumCode (G i) (s.2 i)) eqs α field hf M E ok coeff vars edge (b:=b) (c:=c) V
    v hz A H i (y i) span u (readTuple test s v A y) (fun k => readTuple test (W k) v A y)
    (fun k => chartEnum (K:=L) (y k) (inv k)) hg hx (fun k => h ((W k).2 i)) hu (h (s.2 i))
  exact eq
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
