import Q473Plus.Effect.MonicCode
namespace Q473Plus.Effect.Payload
open Polynomial NumberField
variable {K : Type} [Field K] [NumberField K] {r : ℕ}

def Represents (l : Coeff) (a : K) : Prop :=
  decodeCoeff l = minpoly ℚ a ∧ IntermediateField.adjoin ℚ {a} = ⊤

def fieldCode [DecidableEq K] (a : K) (gen : IntermediateField.adjoin ℚ {a} = ⊤)
    (r : ℕ) (rank : Module.finrank ℚ K = r) : {l : Coeff // Represents l a} := by
  have deg := ((Field.primitive_element_iff_minpoly_natDegree_eq ℚ a).mp gen).trans rank
  have mon := minpoly.monic (IsIntegral.of_finite ℚ a)
  let decode := fun k => (Encodable.decode (α := List ℚ) k).getD []
  have onto : Function.Surjective decode := fun l => ⟨Encodable.encode l,by
    simp only [decode,Encodable.encodek,Option.getD_some]⟩
  let check := fun l : List ℚ => decide (l.length = r ∧ value a (monicCode l) = 0)
  have hit : ∃ l, check l = true := by
    obtain ⟨l,hl⟩ := monic_complete _ mon
    refine ⟨l,decide_eq_true ⟨?_,?_⟩⟩
    · rw [← (monic_spec l).2,hl,deg]
    · rw [← decode_value,hl,minpoly.aeval]
  let sol := certificate decode onto check hit
  have ok : sol.val.length = r ∧ value a (monicCode sol.val) = 0 :=
    of_decide_eq_true sol.property
  refine ⟨monicCode sol.val,?_,gen⟩
  apply eq_of_monic_of_dvd_of_natDegree_le mon (monic_spec _).1
  · exact minpoly.dvd ℚ a ((decode_value a _).trans ok.2)
  · rw [(monic_spec _).2,ok.1,deg]

def fieldPresentation [DecidableEq K] [Encodable K] (u : Fin r → K)
    (b : Module.Basis (Fin r) ℤ (𝓞 K)) (eq : ∀ i, u i = (b i : K)) :
    Σ a : K, {l : Coeff // Represents l a} := by
  let a := generator u b eq
  have rank : Module.finrank ℚ K = r := by
    rw [← NumberField.totalWeight_eq_finrank,weight_basis b]
  exact ⟨a.val,fieldCode a.val a.property r rank⟩
end Q473Plus.Effect.Payload
