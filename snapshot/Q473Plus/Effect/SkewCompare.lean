import Q473Plus.Effect.ProductMatrix
import Q473Plus.Effect.SkewPair
import Q473Plus.Effect.FourReduction
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473Plus.Effect.Coleman Q473.Polar
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety)
    {E R : Type} [Ring E] [Ring R] (identify : E ≃+* ↥(geometricEndRing P.variety))
    {L : Subring R} (e : ↥(groundOrder A) ≃+* ↥L) (N : ℕ)

set_option maxHeartbeats 1800000 in
theorem four_level (U : invariantRing (realConjugation P.variety identify))
    (x : ↥(division B.variety.Points N) × ↥(division B.variety.Points N)) (i : Fin 4) :
    fourDivision B N (levelAction P.variety identify (divisionPair P.points N) U.val x) i =
    ∑ j, groundLevel N e (e (groundFourEquiv B P (invariantGround P.variety identify U) i j))
      (fourDivision B N x j) := by
  apply Subtype.ext
  rw [fourDivision_val B P]
  let t := divisionPair P.points N
  have eq := levelAction_apply P.variety identify t U.val (t.symm x)
  rw [t.apply_symm_apply] at eq
  rw [eq]
  let f := (division A.Points N).subtype
  change _ = f (∑ j : Fin 4, groundLevel N e (e (groundFourEquiv B P (invariantGround P.variety identify U) i j)) (fourDivision B N x j))
  rw [map_sum]
  conv_lhs => rw [← four_sum B P (t.symm x).val,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change _ = (e.symm (e (groundFourEquiv B P (invariantGround P.variety identify U) i j))).val (fourDivision B N x j).val
  rw [e.symm_apply_apply,fourDivision_val B P]
  rfl

set_option maxHeartbeats 2000000 in
theorem skew_compare {V : Type} [NormedAddCommGroup V] [Module ℚ V] [Module R V] [SMulCommClass R ℚ V]
    (D₀ : AddSubgroup (V × ↥(division A.Points N)))
    (act : ∀ z : L, ∀ v x, (v,x) ∈ D₀ → (z.val • v,groundLevel N e z x) ∈ D₀) :
    let D := pairReduction D₀ (divisionPair B.points N)
    let ρ := levelAction P.variety identify (divisionPair P.points N)
    ∀ U : invariantRing (realConjugation P.variety identify), ∀ v : Pairs V,
    ∀ x : ↥(division B.variety.Points N) × ↥(division B.variety.Points N),
    (v.1,x.1) ∈ D → (v.2,x.2) ∈ D →
    let w := pack.symm (fourRep R V (productMatrix B P identify e U) (pack v))
    (w.1,(ρ U.val x).1) ∈ D ∧ (w.2,(ρ U.val x).2) ∈ D := by
  intro D ρ U v x h₁ h₂ w
  have h := (fourReduction_iff B N D₀ v x).mp ⟨h₁,h₂⟩
  apply (fourReduction_iff B N D₀ w (ρ U.val x)).mpr
  intro i
  unfold w ρ
  rw [LinearEquiv.apply_symm_apply,fourRep_apply,four_level B P identify e]
  let z := fun j => e (groundFourEquiv B P (invariantGround P.variety identify U) i j)
  have a := D₀.sum_mem (t := (Finset.univ : Finset (Fin 4))) (f := fun j => ((z j).val • pack v j,groundLevel N e (z j) (fourDivision B N x j)))
    (fun j _ => act (z j) _ _ (h j))
  simp only [Fin.sum_univ_four,Prod.mk_add_mk] at a ⊢
  exact a
end Q473Plus.Effect.RankTables
