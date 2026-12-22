import Q473Plus.Effect.HeightRecipe
import Q473Plus.Effect.ChartEnumCode
import Q473Plus.Effect.EncodedDenCheck
import Q473Plus.Effect.FractionProd

namespace Q473Plus.Effect.Payload
open Atlas
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Encodable K]
    {n m l : ℕ} (test : Formula K (Fin n) → Bool)
    (G : Fin m → FractionPair K n) (z : FractionPair K n)

def localFormulaCheck (p : Formula K (Fin m)) : Bool :=
  fractionTest test (FractionPair.subst G p) z

def localFormulaScan (check : Formula K (Fin m) → Bool) (hit : ∃ p, check p = true) :=
  let decode := fun k => (Encodable.decode (α := Formula K (Fin m)) k).getD (.coeff 0)
  have onto : Function.Surjective decode := fun p => ⟨Encodable.encode p,by simp [decode]⟩
  (certificate decode onto check hit).val

def localFormulaCode (hit : ∃ p, localFormulaCheck test G z p = true) :=
  localFormulaScan (localFormulaCheck test G z) hit

variable (X : Fin l → FractionPair K n) (Y : J → FractionPair K n)
variable [DecidableEq S] (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)

section
variable (A : Subalgebra K S) (x : Fin m → A) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (y : A) (hg : ∀ i, representsFraction v (G i) (x i : S))
    (hy : representsFraction v z (y : S))

include hz hg hy in
theorem localFormulaCode_correct :
    ∃ hit : ∃ p, localFormulaCheck test G z p = true,
      localFormulaCode test G z hit = (localFormula x full y).val := by
  have eq : localFormulaCheck test G z = fun p => decide (chartExpression x p = y) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    rw [localFormulaCheck, decide_eq_true_eq, fractionTest_eval test v hz
      (FractionPair.subst_rep hg p) hy]
    change chartExpression (fun i => A.val (x i)) p = A.val y ↔ _
    rw [← expression_map A.val x]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg A.val h⟩
  unfold localFormulaCode
  rw [eq]
  exact ⟨⟨(localFormula x full y).val, decide_eq_true (localFormula x full y).property⟩,rfl⟩
end

def heightRecipeHit (b c : ℕ) : Prop :=
  (∀ w : Fin (b+c) → Fin l, ∃ p, localFormulaCheck test G
    (FractionPair.prodCode fun k => X (w k)) p = true) ∧
  (∀ z : J × Fin l, ∃ p, localFormulaCheck test G
    (FractionPair.mul (Y z.1) (FractionPair.pow (X z.2) c)) p = true)

def heightRecipeCode (b c : ℕ) (hit : heightRecipeHit test G X Y b c) :
    HeightRecipe K J m l b c :=
  (fun w => localFormulaCode test G (FractionPair.prodCode fun k => X (w k)) (hit.1 w),
   fun z => localFormulaCode test G
     (FractionPair.mul (Y z.1) (FractionPair.pow (X z.2) c)) (hit.2 z))

set_option maxHeartbeats 800000 in
include hz in
theorem heightRecipeCode_correct (A : J → Subalgebra K S)
    (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
    (b c : ℕ) (j : J) (x : Fin m → A j) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (hg : ∀ i, representsFraction v (G i) (x i : S))
    (hx : ∀ i, representsFraction v (X i) ((H i).2 j : S))
    (hy : ∀ i, representsFraction v (Y i) ((T i).2 j : S)) :
    ∃ hit : heightRecipeHit test G X Y b c,
      heightRecipeCode test G X Y b c hit = (heightRecipe A H T b c j x full).val := by
  have pos (w : Fin (b+c) → Fin l) := localFormulaCode_correct test G
    (FractionPair.prodCode fun k => X (w k)) v hz (A j) x full
    (∏ k, (H (w k)).2 j) hg (by
      change representsFraction v _ ((A j).val (∏ k, (H (w k)).2 j))
      rw [map_prod]
      exact FractionPair.prodCode_rep (f := fun k => X (w k))
        (g := fun k => ((H (w k)).2 j : S)) (fun k => hx (w k)))
  have neg (z : J × Fin l) := localFormulaCode_correct test G
    (FractionPair.mul (Y z.1) (FractionPair.pow (X z.2) c)) v hz (A j) x full
    ((T z.1).2 j * (H z.2).2 j ^ c) hg (by
      change representsFraction v _ ((A j).val ((T z.1).2 j * (H z.2).2 j ^ c))
      rw [map_mul,map_pow]
      exact FractionPair.mul_rep (hy z.1) (FractionPair.pow_rep (hx z.2) c))
  have hit : heightRecipeHit test G X Y b c :=
    ⟨fun w => (pos w).choose, fun z => (neg z).choose⟩
  refine ⟨hit, Prod.ext ?_ ?_⟩
  · exact funext fun w => (pos w).choose_spec
  · exact funext fun z => (neg z).choose_spec
end Q473Plus.Effect.Payload

