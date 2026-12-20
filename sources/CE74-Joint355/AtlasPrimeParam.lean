import CommonSpecialize
import Q473Plus.Effect.QuerySpecialization
import Q473Plus.Effect.GeometricChartGate

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
  [Algebra L Ω] [IsScalarTower K L Ω] {n c : ℕ}

def primeWord (p : Formula K (Fin n ⊕ Fin c)) : Formula (K ⊕ Fin c) (Fin n) :=
  p.recode (fun k => .coeff (.inl k)) (Sum.elim Formula.var (fun i => .coeff (.inr i)))

def paramPrime (E : List (Formula K (Fin n ⊕ Fin c))) : Query K (Fin c) :=
  realize (chartPrimeQuery (.inl 1) (E.map primeWord)) Empty.elim

theorem primeWord_poly (y : Fin c → L) (p : Formula K (Fin n ⊕ Fin c)) :
    (primeWord p).poly (familyCoeff id (algebraMap L Ω ∘ y)) =
      (specializeGraphParameter y p).poly (algebraMap L Ω) := by
  unfold primeWord
  induction p with
  | var i => cases i <;> simp [Formula.recode, Formula.poly, specializeGraphParameter, familyCoeff]
  | coeff t => simp [Formula.recode, Formula.poly, specializeGraphParameter, familyCoeff,
      IsScalarTower.algebraMap_apply K L Ω]
  | _ => simp_all [Formula.recode, Formula.poly, specializeGraphParameter]

private theorem primeRange {α β γ : Type} (E : List α) (f : α → β) (g : β → γ) :
    Set.range (fun j : Fin (E.map f).length => g ((E.map f).get j)) =
      (g ∘ f) '' {p | p ∈ E} := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨p, hp, eq⟩ := List.mem_map.mp ((E.map f).get_mem j)
    exact ⟨p, hp, congrArg g eq⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (List.mem_map.mpr
      (show ∃ a ∈ E, f a = f p from ⟨p, hp, rfl⟩))
    exact ⟨j, congrArg g hj⟩

theorem paramPrime_spec [IsAlgClosed Ω] (ref : SimmonsTowsner Ω) (hn : 0 < n)
    (y : Fin c → L) (E : List (Formula K (Fin n ⊕ Fin c)))
    (rad : (Payload.chartIdealOver Ω (E.map (specializeGraphParameter y))).IsRadical) :
    holds id (paramPrime E) (algebraMap L Ω ∘ y) ↔
      (Payload.chartIdealOver Ω (E.map (specializeGraphParameter y))).IsPrime := by
  let v : K ⊕ Fin c → Ω := familyCoeff id (algebraMap L Ω ∘ y)
  have same : Ideal.span (Set.range fun j : Fin (E.map primeWord).length =>
      ((E.map primeWord).get j).poly v) =
      Payload.chartIdealOver Ω (E.map (specializeGraphParameter y)) := by
    unfold Payload.chartIdealOver
    rw [primeRange E primeWord (fun p => p.poly v),
      primeRange E (specializeGraphParameter y) (fun p => p.poly (algebraMap L Ω))]
    exact congrArg (fun g : Formula K (Fin n ⊕ Fin c) → MvPolynomial (Fin n) Ω =>
      Ideal.span (g '' {p | p ∈ E})) (funext (primeWord_poly (Ω := Ω) y))
  unfold paramPrime
  rw [realize_spec, show (algebraMap L Ω ∘ y) ∘ (Empty.elim : Empty → Fin c) =
    (Empty.elim : Empty → Ω) from funext (fun i => nomatch i)]
  rw [← same] at rad ⊢
  exact chartPrimeQuery_spec ref hn v (.inl 1) (by simp [v, familyCoeff]) _ rad

#print axioms paramPrime_spec
end Q473Plus.Effect.Atlas.Query
