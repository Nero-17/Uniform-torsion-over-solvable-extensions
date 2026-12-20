import Q473Plus.Effect.PacketEquation
namespace Q473Plus.Effect.Payload
open NumberField Polynomial
variable {K : Type} [Field K] [NumberField K] {r : ℕ}

noncomputable def decodeCoeff (l : Coeff) : Polynomial ℚ :=
  l.foldr (fun z p => C (z.1 / (z.2 : ℚ)) + X * p) 0

theorem decode_value (a : K) (p : Coeff) : aeval a (decodeCoeff p) = value a p := by
  induction p with
  | nil => simp [decodeCoeff,value]
  | cons z p ih =>
    rw [show decodeCoeff (z :: p) = C (z.1 / (z.2 : ℚ)) + X * decodeCoeff p from rfl,
      map_add,map_mul,aeval_X,aeval_C,ih,map_div₀,map_intCast,map_natCast]
    rfl

theorem generates_of_codes (b : Module.Basis (Fin r) ℤ (𝓞 K)) (a : K) (p : Fin r → Coeff)
    (ok : ∀ i, value a (p i) = (b i : K)) : IntermediateField.adjoin ℚ {a} = ⊤ := by
  let B := Module.Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) K b
  let V := (IntermediateField.adjoin ℚ {a}).toSubalgebra.toSubmodule
  have sub : Submodule.span ℚ (Set.range B) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change B i ∈ (IntermediateField.adjoin ℚ {a}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsAlgebraic.of_finite ℚ a),Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨decodeCoeff (p i),(decode_value a _).trans ((ok i).trans
      (Module.Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) K b i).symm)⟩
  rw [B.span_eq] at sub
  exact top_unique (fun x _ => sub (Submodule.mem_top : x ∈ (⊤ : Submodule ℚ K)))

def generator [Encodable K] [DecidableEq K] (u : Fin r → K) (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (eq : ∀ i, u i = (b i : K)) :
    {a : K // IntermediateField.adjoin ℚ {a} = ⊤} := by
  let decode := fun k => (Encodable.decode (α := K × (Fin r → Coeff)) k).getD (0,fun _ => [])
  have onto : Function.Surjective decode := fun p => ⟨Encodable.encode p,by
    simp only [decode,Encodable.encodek,Option.getD_some]⟩
  let check := fun z : K × (Fin r → Coeff) => decide (∀ i, value z.1 (z.2 i) = u i)
  have hit : ∃ z, check z = true := by
    obtain ⟨a,ha⟩ := Field.exists_primitive_element ℚ K
    exact ⟨(a,fun i => (encode a ha (u i)).val),decide_eq_true
      (fun i => (encode a ha (u i)).property)⟩
  let sol := certificate decode onto check hit
  exact ⟨sol.val.1,generates_of_codes b sol.val.1 sol.val.2 (fun i => (of_decide_eq_true sol.property i).trans (eq i))⟩
end Q473Plus.Effect.Payload
