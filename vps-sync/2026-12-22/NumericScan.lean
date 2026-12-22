import NumericOutput
import Q473Plus.Effect.ScalarSearch

namespace Q473Plus.Effect.Payload
variable {K J : Type} [Field K] {m : ℕ}
  [DecidableEq (MvPolynomial J K)] [DecidableEq (Polynomial K)]
  (u : ℕ → Polynomial K) (v : ℕ → MvPolynomial J K)
  (g : Fin m → MvPolynomial J K) (k : J)

def numericRawTest {R : Type} [CommRing R] [DecidableEq R] (nz : ℕ → Bool)
    (eval : ℕ → R) (coeff : ℕ → R) (eqs : Fin m → R) (i : ℕ) : Bool :=
  let a := (Encodable.decode (α := ℕ × (Fin m → ℕ)) i).getD (0,0)
  nz a.1 && decide ((∑ j, coeff (a.2 j) * eqs j) = eval a.1)

def numericRawIndex (test : ℕ → Bool) (h : ∃ i, test i = true) (arity : ℕ) : ℕ :=
  let i := (scalarSearch _ h 0 (Nat.zero_le _)).val
  ((Encodable.decode (α := ℕ × (Fin arity → ℕ)) i).getD (0,0)).1

noncomputable def numericTest : ℕ → Bool :=
  numericRawTest (fun a => decide (u a ≠ 0))
    (fun a => Polynomial.aeval (MvPolynomial.X k : MvPolynomial J K) (u a)) v g

theorem numericTestHit (hu : Function.Surjective u) (hv : Function.Surjective v)
    (p : Polynomial K) (nz : p ≠ 0)
    (mem : Polynomial.aeval (MvPolynomial.X k : MvPolynomial J K) p ∈ Ideal.span (Set.range g)) :
    ∃ i, numericTest u v g k i = true := by
  obtain ⟨a,rfl⟩ := hu p
  obtain ⟨coeff,eq⟩ := Ideal.mem_span_range_iff_exists_fun.mp mem
  choose b hb using fun j => hv (coeff j)
  refine ⟨Encodable.encode (a,b),?_⟩
  simp only [numericTest,numericRawTest,Encodable.encodek,Option.getD_some,
    Bool.and_eq_true,decide_eq_true_eq,hb]
  exact ⟨nz,eq⟩

noncomputable def numericScan (h : ∃ i, numericTest u v g k i = true) : Polynomial K :=
  u (numericRawIndex _ h m)

theorem numericScanSpec (h : ∃ i, numericTest u v g k i = true) :
    numericScan u v g k h ≠ 0 ∧
    Polynomial.aeval (MvPolynomial.X k : MvPolynomial J K)
      (numericScan u v g k h) ∈ Ideal.span (Set.range g) := by
  have ok := (scalarSearch _ h 0 (Nat.zero_le _)).property
  simp only [numericTest,numericRawTest,Bool.and_eq_true] at ok
  have nz := of_decide_eq_true ok.1
  have eq := of_decide_eq_true ok.2
  exact ⟨nz,Ideal.mem_span_range_iff_exists_fun.mpr ⟨_,eq⟩⟩

end Q473Plus.Effect.Payload
