import Q473Plus.Effect.SemisimpleTrace
import Q473.Main.ArithmeticUniformity

namespace Q473Plus.Effect.RankTables
open Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety
open Q473.PolarBridge AlgebraicGeometry
open scoped TensorProduct

theorem faithful_gram {R H : Type} [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R]
    [AddCommGroup H] [IsSemisimpleRing (ℚ ⊗[ℤ] R)] {k : ℕ}
    (ρ : R →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (Fin k → ℤ)) (inj : Function.Injective ρ) :
    let A := fun i => matrixAction ρ b (Module.finBasis ℤ R i)
    (Matrix.of fun s t => (A s * A t).trace).det ≠ 0 := by
  intro A hz
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let f := matrixAction ρ b
  let B := Module.finBasis ℤ R
  let x := ∑ t, v t • B t
  have hmul (a c : R) : f (a*c) = f a * f c := by
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨w,hw⟩ := b.surjective (Pi.single i 1)
    rw [← hw,← Matrix.mulVec_mulVec]
    simp only [f,matrixAction_mulVec,map_mul]
    rfl
  have htrace (i : Fin (Module.finrank ℤ R)) : (f (B i) * f x).trace = 0 := by
    refine Eq.trans ?_ (congrFun hker i)
    change _ = ∑ t, (f (B i) * f (B t)).trace * v t
    unfold x
    rw [map_sum,Finset.mul_sum,Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [map_zsmul,mul_smul_comm,
      Matrix.trace_smul,zsmul_eq_mul,Int.cast_id,mul_comm]
  obtain ⟨y,n,hn,hxy⟩ := sandwich_order x
  have htr : (f (x*y)).trace = 0 := by
    rw [hmul,Matrix.trace_mul_comm]
    obtain ⟨c,hc⟩ := finBasis_generates R y
    rw [← hc]
    change (f (∑ t, c t • B t) * f x).trace = _
    simp only [map_sum,map_zsmul,Finset.sum_mul,smul_mul_assoc,Matrix.trace_sum,
      Matrix.trace_smul,htrace,smul_zero,Finset.sum_const_zero]
  have hm : f (x*y) * f (x*y) = n • f (x*y) := by
    rw [← hmul,← mul_assoc,hxy,smul_mul_assoc,map_nsmul]
  have h0 := trace_scaled_projection _ n hn hm htr
  have hy : f (x*y*x) = 0 := by rw [hmul,h0,zero_mul]
  rw [hxy,map_nsmul,← natCast_zsmul] at hy
  have fx : f x = 0 := (smul_eq_zero.mp hy).resolve_left (by exact_mod_cast hn.ne')
  have hx : x = 0 := by
    apply inj
    ext w
    apply b.injective
    rw [← matrixAction_mulVec ρ b x,show matrixAction ρ b x = 0 from fx,
      Matrix.zero_mulVec,map_zero,LinearMap.zero_apply,map_zero]
  apply hv
  exact funext (Fintype.linearIndependent_iff.mp B.linearIndependent v hx)

theorem member_gram_ne_zero {g d : ℕ} (i : Member g d)
    [Module.Free ℤ (MemberOrder i)] [Module.Finite ℤ (MemberOrder i)]
    (comparison : ComplexComparisonAll) (ss : GroundSemisimplicity) :
    let A := fun t => matrixAction (chosenHomology comparison i)
      (homologyCoordinates (chosenTorus comparison i).rank) (Module.finBasis ℤ (MemberOrder i) t)
    (Matrix.of fun s t => (A s * A t).trace).det ≠ 0 := by
  obtain ⟨F,hF,_,_,_,eq,_⟩ := member_end_field_bound i (chosenHomology comparison i)
    (chosenTorus comparison i).faithful (chosenTorus comparison i).rank
  let : NumberField F := NumberField.of_module_finite i.K F
  obtain ⟨B⟩ := exists_pullback_model i.variety (baseSpecMap F)
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ)
    (naturalFieldRingEquiv F B).toIntAlgEquiv
  have hs : IsSemisimpleRing (ℚ ⊗[ℤ] ↥(fixedEndRing i.variety F)) :=
    e.toRingEquiv.isSemisimpleRing_iff.mp (ss B.variety)
  rw [eq] at hs
  exact faithful_gram (chosenHomology comparison i)
    (homologyCoordinates (chosenTorus comparison i).rank) (chosenTorus comparison i).faithful

end Q473Plus.Effect.RankTables
