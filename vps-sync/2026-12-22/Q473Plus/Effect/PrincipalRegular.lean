import Q473Plus.Effect.RegularFrames
namespace Q473Plus.Effect.Atlas
open Query MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p n b : ℕ}
namespace RegularFrames
def principal (domain : Query R (Fin n)) (u : Fin b → Formula R (Fin n))
    (num den : Fin b → Fin p → Formula R (Fin n)) : RegularFrames R p n b where
  chart j := .both domain (.atom (.neg (.zero (u j))))
  num := num
  den := den

variable (c : R → k) (domain : Query R (Fin n)) (u : Fin b → Formula R (Fin n))
    (num den : Fin b → Fin p → Formula R (Fin n))
theorem principal_spec (j : Fin b) (x : Fin n → Ω) :
    holds c ((principal domain u num den).chart j) x ↔
      holds c domain x ∧ aeval x ((u j).poly c) ≠ 0 := Iff.rfl

theorem cover_of_span (I : Ideal (MvPolynomial (Fin n) k))
    (cover : (1 : MvPolynomial (Fin n) k) ∈ I ⊔ Ideal.span (Set.range fun j => (u j).poly c))
    (x : Fin n → Ω) (hx : holds c domain x) (vanish : ∀ t ∈ I, aeval x t = 0) :
    ∃ j, holds c ((principal domain u num den).chart j) x := by
  by_contra h
  have le : I ⊔ Ideal.span (Set.range fun j => (u j).poly c) ≤
      RingHom.ker (aeval x : MvPolynomial (Fin n) k →ₐ[k] Ω).toRingHom := by
    refine sup_le (fun t ht => vanish t ht) (Ideal.span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    change aeval x ((u j).poly c) = 0
    by_contra hn
    exact h ⟨j,hx,hn⟩
  have bad : aeval x (1 : MvPolynomial (Fin n) k) = 0 := le cover
  simp at bad

theorem unit_of_power (j : Fin b) (x : Fin n → Ω)
    (hx : holds c ((principal domain u num den).chart j) x)
    (i : Fin p) (m : ℕ) (f : MvPolynomial (Fin n) k)
    (eq : aeval x (((u j).poly c)^m - (den j i).poly c * f) = 0) :
    aeval x ((den j i).poly c) ≠ 0 := by
  rw [map_sub, map_pow, map_mul, sub_eq_zero] at eq
  intro h
  rw [h,zero_mul] at eq
  exact pow_ne_zero m ((principal_spec c domain u num den j x).mp hx).2 eq
end RegularFrames
end Q473Plus.Effect.Atlas
