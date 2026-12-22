import Q473Plus.Effect.PrincipalToFine
namespace Q473Plus.Effect.Atlas
open Query MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p n b : ℕ}
namespace RegularFrames
variable (c : R → k) (domain : Query R (Fin n)) (u : Fin b → Formula R (Fin n))
    (num den : Fin b → Fin p → Formula R (Fin n))
theorem cover_localized (I : Ideal (MvPolynomial (Fin n) k))
    (g : MvPolynomial (Fin n) k) (cover : g ∈ I ⊔ Ideal.span (Set.range fun j => (u j).poly c))
    (x : Fin n → Ω) (hx : holds c domain x) (nz : aeval x g ≠ 0) (vanish : ∀ t ∈ I, aeval x t = 0) :
    ∃ j, holds c ((principal domain u num den).chart j) x := by
  by_contra h
  have le : I ⊔ Ideal.span (Set.range fun j => (u j).poly c) ≤
      RingHom.ker (aeval x : MvPolynomial (Fin n) k →ₐ[k] Ω).toRingHom := by
    refine sup_le (fun t ht => vanish t ht) (Ideal.span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    change aeval x ((u j).poly c) = 0
    by_contra hn
    exact h ⟨j,hx,hn⟩
  exact nz (le cover)

def locallyClosedFine (one : R) (valid : Query R (Fin p)) (orbit : Query R (Fin p ⊕ Fin p))
    {T : Type} (point : T → Fin n → Ω) (inj : Function.Injective point)
    (classify : (Fin p → Ω) → T → Prop)
    (exist : ∀ t, holds c valid t ↔ ∃ z, classify t z)
    (equiv : ∀ s t, holds c orbit (Sum.elim s t) ↔ ∃ z, classify s z ∧ classify t z)
    (unique : ∀ t z w, classify t z → classify t w → z = w)
    (base : ∀ x : Fin n → Ω, holds c domain x ↔ ∃ z, point z = x)
    (I : Ideal (MvPolynomial (Fin n) k))
    (vanish : ∀ z, ∀ t ∈ I, aeval (point z) t = 0)
    (cover : ∀ z, ∃ g ∈ I ⊔ Ideal.span (Set.range fun j => (u j).poly c),
      aeval (point z) g ≠ 0)
    (reg : ∀ j i, ∃ (m : ℕ) (f : MvPolynomial (Fin n) k),
      ((u j).poly c)^m - (den j i).poly c * f ∈ I)
    (correct : ∀ j z, aeval (point z) ((u j).poly c) ≠ 0 →
      classify ((principal domain u num den).value c j (point z)) z) :
    FineFrames (Ω := Ω) c valid orbit ((principal domain u num den).graph one) := by
  refine toFine _ c one valid orbit point inj classify exist equiv unique ?_ ?_ ?_ ?_
  · intro z
    obtain ⟨g,hg,nz⟩ := cover z
    exact cover_localized c domain u num den I g hg (point z)
      ((base _).mpr ⟨z,rfl⟩) nz (vanish z)
  · exact fun j x h => (base _).mp ((principal_spec c domain u num den j x).mp h).1
  · intro j z h i
    obtain ⟨m,f,hm⟩ := reg j i
    exact unit_of_power c domain u num den j (point z) h i m f (vanish z _ hm)
  · exact fun j z h => correct j z ((principal_spec c domain u num den j _).mp h).2
end RegularFrames
end Q473Plus.Effect.Atlas
