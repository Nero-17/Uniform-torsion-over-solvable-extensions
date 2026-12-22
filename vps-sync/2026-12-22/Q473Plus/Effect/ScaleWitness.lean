import Q473Plus.Effect.ScaleTuple
import Q473Plus.Effect.SectionGateCode
import Q473Plus.Effect.ScaleSum
namespace Q473Plus.Effect
open Payload
variable {K S J : Type} [Field K] [Field S] [Algebra K S]
  (A : J → Subalgebra K S) (u : Sˣ) {l : ℕ}

def scaleWitness (w : SectionWitness A l) : SectionWitness A l :=
  let ⟨e,b,c,s,W,v,U⟩ := w
  ⟨e,b,c,(s.1 / (u:S),s.2),fun j => ((W j).1 * (u:S)^b,(W j).2),v,U⟩

theorem scaleWitness_surjective : Function.Surjective (scaleWitness A u (l:=l)) := by
  intro w
  refine ⟨scaleWitness A u⁻¹ w,?_⟩
  rcases w with ⟨e,b,c,s,W,v,U⟩
  have wh : (fun j => ((W j).1 * ((↑(u⁻¹) : S)^b) * (u:S)^b,(W j).2)) = W := by
    funext j
    rw [mul_assoc,← mul_pow,Units.inv_mul,one_pow,mul_one]
  simp only [scaleWitness,wh,div_div,Units.inv_mul,div_one]

theorem scaleTuple_iff (h t : J → Sˣ) (d : ℤ × ℤ) (s : S × (∀ j, A j)) :
    (s.1 * (u:S)^d.1,s.2) ∈ tupleSpace A (fun j => h j / u) t d ↔ s ∈ tupleSpace A h t d := by
  refine ⟨fun hs => ?_,scaleTuple A h t u d s⟩
  simpa only [mul_div_cancel_right₀ _ (zpow_ne_zero _ u.ne_zero)] using
    unscaleTuple A h t u d _ hs

set_option maxHeartbeats 1500000 in
theorem scaleWitness_gate [Fintype J] [DecidableEq S] (h t : J → Sˣ)
    (H : Fin l → S × (∀ j, A j)) (w : SectionWitness A l) :
    witnessGate A (fun j => h j / u) t (fun i => ((H i).1 * (u:S),(H i).2)) (scaleWitness A u w) =
      witnessGate A h t H w := by
  rcases w with ⟨e,b,c,s,W,v,U⟩
  have hs := scaleTuple_iff A u h t (-1,e) s
  have hw := fun j => scaleTuple_iff A u h t (b,-1) (W j)
  simp only [tuple_coordinate_iff,zpow_neg_one,← div_eq_mul_inv,zpow_natCast] at hs hw
  have nz : (s.1 / (u:S),s.2) ≠ (0 : S × (∀ j,A j)) ↔ s ≠ 0 := by
    rw [Ne, Ne, Prod.ext_iff,Prod.ext_iff]
    simp [div_eq_zero_iff,u.ne_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [scaleWitness,witnessGate,sectionGate,decide_eq_true_eq,hs,hw,nz]
  iterate 5 apply and_congr_right'
  exact
    scaleSumIff (fun i => (H i).1) e b c s.1 (fun j => (W j).1) U u
end Q473Plus.Effect
