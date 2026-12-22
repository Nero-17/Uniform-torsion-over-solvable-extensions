import Q473Plus.Effect.ExpressionFirst
import Q473Plus.Effect.PortalFirst
import Q473Plus.Effect.OnePatch
import Q473Plus.Effect.EncodedDenCheck

namespace Q473Plus.Effect.Payload
open Atlas
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Encodable K]
    {l n : ℕ} (test : Formula K (Fin n) → Bool)
    (X : Fin l → FractionPair K n) (U W : FractionPair K n)

def portalFractionCheck (z : ℕ × Formula K (Fin l)) : Bool :=
  fractionTest test (FractionPair.subst X z.2)
    (FractionPair.mul W (FractionPair.pow U z.1))

def portalUnitCheck (p : Formula K (Fin l)) : Bool :=
  fractionTest test (FractionPair.subst X p) U

variable [DecidableEq S] (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)

include hz in
theorem portalBind (x : Fin l → S) (B : Subalgebra K S)
    (coord : B = Algebra.adjoin K (Set.range x)) (u : B) (nu : (u : S) ≠ 0)
    (w : S) (hw : w ∈ openRing B u)
    (hx : ∀ i, representsFraction v (X i) (x i))
    (hu : representsFraction v U (u : S)) (hc : representsFraction v W w) :
    ∃ hit : ∃ z, portalFractionCheck test X U W z = true,
    ∃ ok : ∃ p, portalUnitCheck test X U p = true,
      let z := portalScan (portalFractionCheck test X U W) hit
      (portalCode x B coord u nu w hw).1 = z.1 ∧
      (portalCode x B coord u nu w hw).2.val =
        .mul z.2 (expressionScan (portalUnitCheck test X U) ok) := by
  have eq : portalFractionCheck test X U W = portalPredicate x (u : S) w := by
    funext z
    apply Bool.eq_iff_iff.mpr
    rw [portalPredicate,decide_eq_true_eq]
    exact fractionTest_eval test v hz (FractionPair.subst_rep hx z.2)
      (FractionPair.mul_rep hc (FractionPair.pow_rep hu z.1))
  obtain ⟨hit,hm,hp⟩ := portalCheck_agrees x B coord u nu w hw _ eq
  have eu : portalUnitCheck test X U = fun p => decide (chartExpression x p = (u : S)) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact fractionTest_eval test v hz (FractionPair.subst_rep hx p) hu
  obtain ⟨ok,he⟩ := expressionCheck_agrees x u.val (by rw [← coord]; exact u.property) _ eu
  exact ⟨hit,ok,hm,hp.trans (congrArg (Formula.mul _) he)⟩

variable [NumberField K] [Finite J] (A : J → Subalgebra K S) (h t : J → Sˣ) {b : ℕ}
    (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))

include hz in
set_option maxHeartbeats 1200000 in
theorem onePatchBind
    (hh : ∀ k, H k ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (ht : ∀ k, T k ∈ tupleSpace A h t (b,-1)) (units : ∀ j, IsUnit ((T j).2 j))
    (c : ℕ) (q : Fin l) (hn : (H q).1 ≠ 0)
    (B : Subalgebra K S) (coord : B = Algebra.adjoin K (Set.range fun i => (H i).1 / (H q).1))
    (u : B) (nu : (u : S) ≠ 0) (i : J) (sub : A i ≤ openRing B u)
    (w : A i) (nw : w ≠ 0) (P : ℝ → Prop)
    (valid : ∀ v : A i →ₐ[K] K, v w ≠ 0 → P (pairHeight A H T b c i v))
    (hx : ∀ k, representsFraction v (X k) ((H k).1 / (H q).1))
    (hu : representsFraction v U (u : S)) (hc : representsFraction v W (w : S)) :
    ∃ hit : ∃ z, portalFractionCheck test X U W z = true,
    ∃ ok : ∃ p, portalUnitCheck test X U p = true,
      (onePatch A h t H T hh pivot ht units c q hn B coord u nu i sub w nw P valid).val =
        .mul (portalScan (portalFractionCheck test X U W) hit).2
          (expressionScan (portalUnitCheck test X U) ok) := by
  obtain ⟨hit,ok,_,hp⟩ := portalBind test X U W v hz (fun k => (H k).1 / (H q).1)
    B coord u nu w.val (sub w.property) hx hu hc
  exact ⟨hit,ok,hp⟩

end Q473Plus.Effect.Payload

