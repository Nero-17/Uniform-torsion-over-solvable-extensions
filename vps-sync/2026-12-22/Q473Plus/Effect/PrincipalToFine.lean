import Q473Plus.Effect.PrincipalRegular
namespace Q473Plus.Effect.Atlas.RegularFrames
open Query MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p n b : ℕ}
    (c : R → k) (domain : Query R (Fin n)) (u : Fin b → Formula R (Fin n))
    (num den : Fin b → Fin p → Formula R (Fin n))

def principalFine (one : R) (valid : Query R (Fin p)) (orbit : Query R (Fin p ⊕ Fin p))
    {T : Type} (point : T → Fin n → Ω) (inj : Function.Injective point)
    (classify : (Fin p → Ω) → T → Prop)
    (exist : ∀ t, holds c valid t ↔ ∃ z, classify t z)
    (equiv : ∀ s t, holds c orbit (Sum.elim s t) ↔ ∃ z, classify s z ∧ classify t z)
    (unique : ∀ t z w, classify t z → classify t w → z = w)
    (base : ∀ x : Fin n → Ω, holds c domain x ↔ ∃ z, point z = x)
    (I : Ideal (MvPolynomial (Fin n) k))
    (vanish : ∀ z, ∀ t ∈ I, aeval (point z) t = 0)
    (cover : (1 : MvPolynomial (Fin n) k) ∈ I ⊔ Ideal.span (Set.range fun j => (u j).poly c))
    (reg : ∀ j i, ∃ (m : ℕ) (f : MvPolynomial (Fin n) k),
      ((u j).poly c)^m - (den j i).poly c * f ∈ I)
    (correct : ∀ j z, aeval (point z) ((u j).poly c) ≠ 0 →
      classify ((principal domain u num den).value c j (point z)) z) :
    FineFrames (Ω := Ω) c valid orbit ((principal domain u num den).graph one) := by
  refine toFine _ c one valid orbit point inj classify exist equiv unique ?_ ?_ ?_ ?_
  · exact fun z => cover_of_span c domain u num den I cover (point z)
      ((base _).mpr ⟨z,rfl⟩) (vanish z)
  · exact fun j x h => (base _).mp ((principal_spec c domain u num den j x).mp h).1
  · intro j z h i
    obtain ⟨m,f,hm⟩ := reg j i
    exact unit_of_power c domain u num den j (point z) h i m f (vanish z _ hm)
  · exact fun j z h => correct j z ((principal_spec c domain u num den j _).mp h).2
end Q473Plus.Effect.Atlas.RegularFrames
