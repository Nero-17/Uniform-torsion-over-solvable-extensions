import NumericMulti
import Q473Plus.Effect.ZeroCheck

namespace Q473Plus.Effect.Payload
open Atlas SparseCertificate
variable {K : Type} [Field K] {m n : ℕ}

def numericCoeffs (c : ℕ → K) : Formula ℕ (Fin n) → Formula K (Fin n)
  | .coeff a => .coeff (c a)
  | .var i => .var i
  | .sub p q => .sub (numericCoeffs c p) (numericCoeffs c q)
  | .add p q => .add (numericCoeffs c p) (numericCoeffs c q)
  | .mul p q => .mul (numericCoeffs c p) (numericCoeffs c q)

theorem numericCoeffs_poly (c : ℕ → K) (f : Formula ℕ (Fin n)) :
    (numericCoeffs c f).poly id = f.poly c := by
  induction f <;> simp_all [numericCoeffs, Formula.poly]

def numericIndices (m i : ℕ) : Fin m → ℕ :=
  (Encodable.decode (α := Fin m → ℕ) i).getD (fun _ => 0)

variable [DecidableEq K]

def numericIdentity (c : ℕ → K) (g : Fin m → Formula K (Fin n))
    (p : Formula K (Fin n)) (i : ℕ) : Bool :=
  zero (expand (.sub (sumFormula (List.ofFn fun j =>
    .mul (numericCoeffs c (numericMultiCode n (numericIndices m i j))) (g j))) p))

theorem numericIdentity_spec (c : ℕ → K) (hc : Function.Surjective c)
    (g : Fin m → Formula K (Fin n)) (p : Formula K (Fin n)) :
    (∃ i, numericIdentity c g p i = true) ↔
      p.poly id ∈ Ideal.span (Set.range fun j => (g j).poly id) := by
  rw [Ideal.mem_span_range_iff_exists_fun]
  simp only [numericIdentity, zero_spec, value_expand, Formula.poly, sumFormula_poly,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply, sub_eq_zero, numericCoeffs_poly]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨fun j => numericMulti c n (numericIndices m i j),h⟩
  · rintro ⟨u,h⟩
    choose d hd using fun j => numericMulti_onto c hc n (u j)
    refine ⟨Encodable.encode d, ?_⟩
    unfold numericMulti at hd
    simpa only [numericIndices, Encodable.encodek, Option.getD_some, hd] using h

end Q473Plus.Effect.Payload
