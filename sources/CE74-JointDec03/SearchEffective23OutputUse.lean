import SearchEffective23Output
namespace Q473Plus.Effect.FiniteProof.RationalCode
open Atlas
variable {L : Type} [Field L] [Algebra ℚ L] {d : ℕ}
  (c : Context) (basis : Module.Basis (Fin c.1) ℚ L)
  (hu : unpack c c.2.1 = basis.equivFun 1)
  (ht : ∀ i j, decodedTable c i j = basis.equivFun (basis i * basis j))
  (x : Fin d → L)
  (hx : ∀ i, unpack c (c.2.2.2.getD i.val []) = basis.equivFun (x i))

include hu ht hx in
theorem outputAt_spec (p : Formula Code (Fin d)) :
    (fun k : Fin c.1 => value (outputAt c (postfixRows p) k.val)) =
      basis.equivFun (chartExpression x (interpreted p)) := by
  obtain ⟨r,h,hr⟩ := executeRows_correct c p
  unfold outputAt
  rw [h]
  change unpack c r = _
  rw [hr, semantic, funext hx]
  apply basis.equivFun.symm.injective
  rw [scalarEval_decode basis _ _ hu ht, LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 1200000 in
include hu ht hx in
theorem fourTest_spec (a b u v : Formula Code (Fin d))
    (hb : chartExpression x (interpreted b) ≠ 0)
    (hv : chartExpression x (interpreted v) ≠ 0) :
    fourTest (c,postfixRows a,postfixRows b,postfixRows u,postfixRows v) = true ↔
      chartExpression x (interpreted a) / chartExpression x (interpreted b) =
      chartExpression x (interpreted u) / chartExpression x (interpreted v) := by
  rw [div_eq_div_iff hb hv]
  change crossRows c.1 (entry c) (outputAt c (postfixRows a)) (outputAt c (postfixRows b))
    (outputAt c (postfixRows u)) (outputAt c (postfixRows v)) = true ↔ _
  rw [crossRows, decide_eq_true_eq]
  simp only [weighted_decode]
  rw [← funext_iff]
  change multiplyCoordinates (decodedTable c) _ _ = multiplyCoordinates (decodedTable c) _ _ ↔ _
  have e := outputAt_spec c basis hu ht x hx
  rw [e a, e v, e u, e b, ← basis.equivFun.symm.injective.eq_iff,
    multiplyCoordinates_correct basis _ ht, multiplyCoordinates_correct basis _ ht]
  simp

#print axioms fourTest_spec
end Q473Plus.Effect.FiniteProof.RationalCode
