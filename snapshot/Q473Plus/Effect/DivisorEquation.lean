import Q473Plus.Effect.IdealEqualityQuery
import Q473Plus.Effect.QuotientDivisor
import Q473Plus.Effect.IdealProducts
namespace Q473Plus.Effect.Atlas.Query
variable {R Ω : Type} [Field Ω] {n m l : ℕ}

noncomputable def equations (c : R → Ω) (a : Fin m → Formula R (Fin n)) :=
  Ideal.span (Set.range fun i => (a i).poly c)

theorem equations_append (c : R → Ω) (g : Fin m → Formula R (Fin n))
    (a : Fin l → Formula R (Fin n)) :
    equations c (Fin.append g a) = equations c g ⊔ equations c a := by
  unfold equations
  rw [← Ideal.span_union]
  congr 1
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.addCases ?_ ?_ i
    · intro j
      exact Or.inl ⟨j,by simp⟩
    · intro j
      exact Or.inr ⟨j,by simp⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨Fin.castAdd l i,by simp⟩
    · exact ⟨Fin.natAdd m i,by simp⟩

def powerList (one : R) (g : Fin m → Formula R (Fin n)) (q : ℕ) :
    Fin (m^q) → Formula R (Fin n) :=
  fun i => formulaProd one fun t => g (finFunctionFinEquiv.symm i t)

theorem prod_poly (c : R → Ω) (one : R) (hc : c one = 1) (g : Fin m → Formula R (Fin n)) :
    (formulaProd one g).poly c = ∏ i, (g i).poly c := by
  induction m with
  | zero => simp [formulaProd,Formula.poly,hc]
  | succ m ih => rw [formulaProd,Formula.poly,ih,Fin.prod_univ_succ];rfl

theorem equations_power (c : R → Ω) (one : R) (hc : c one = 1)
    (g : Fin m → Formula R (Fin n)) (q : ℕ) :
    equations c (powerList one g q) = equations c g ^ q := by
  unfold equations
  rw [ideal_power_products]
  simp only [powerList,prod_poly c one hc]
  congr 1
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨finFunctionFinEquiv.symm i,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨finFunctionFinEquiv t,by simp⟩

def divisorEquation (one : R) (a : Fin l → Formula R (Fin n))
    (g : Fin m → Formula R (Fin n)) (f : Formula R (Fin n)) (q : ℕ) :=
  idealEqual one (Fin.append (powerList one g q) a) (Fin.append (fun _ : Fin 1 => f) a)

theorem divisorEquation_spec [Infinite Ω] (ref : HermannBound Ω)
    (c : R → Ω) (one : R) (hc : c one = 1) (a : Fin l → Formula R (Fin n))
    (g : Fin m → Formula R (Fin n)) (f : Formula R (Fin n)) (q : ℕ) :
    holds c (divisorEquation one a g f q) (Empty.elim : Empty → Ω) ↔
      ((equations c g).map (Ideal.Quotient.mk (equations c a))) ^ q =
        Ideal.span {Ideal.Quotient.mk (equations c a) (f.poly c)} := by
  rw [divisorEquation,idealEqual_spec ref c one hc,quotient_divisor]
  change equations c (Fin.append (powerList one g q) a) =
    equations c (Fin.append (fun _ : Fin 1 => f) a) ↔ _
  rw [equations_append,equations_append,equations_power c one hc]
  simp [equations]
end Q473Plus.Effect.Atlas.Query
