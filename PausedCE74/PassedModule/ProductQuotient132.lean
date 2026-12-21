import QuotientIso132
import InverseQuotient130
import ProductExchange126
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473Plus.Effect.Payload
namespace Cartier473
variable {S D : Scheme.{0}} [IsAffine S] {I : Type}
local notation "P" => S ⨯ projective I

set_option backward.isDefEq.respectTransparency false in
theorem productQuotient132 (d : D ⟶ P) (j k : I) (U V : (P).affineOpens)
    (hj : U ≤ standard_open09 S j) (hk : U ≤ standard_open09 S k)
    (h : V ≤ U) (n : ℕ) :
    let a := (standard_open09 S j).1.ι
    let b := (standard_open09 S k).1.ι
    let A := fun W : (P).affineOpens =>
      Γ((standard_open09 S j).1.toScheme, a ⁻¹ᵁ W.1) ⧸ inversePower130 a d W n
    let B := fun W : (P).affineOpens =>
      Γ((standard_open09 S k).1.toScheme, b ⁻¹ᵁ W.1) ⧸ inversePower130 b d W n
    ∃ (t : A U ≃+* B U) (u : A V ≃+* B V),
      (∀ x, inverseQuotient130 b d h n (t x) = u (inverseQuotient130 a d h n x)) ∧
      (∀ y, inverseQuotient130 a d h n (t.symm y) = u.symm (inverseQuotient130 b d h n y)) := by
  intro a b A B
  obtain ⟨t,u,ht,hu,comm,_⟩ := productExchange126 d j k U V hj hk h n
  have et : t.hom.hom.comp (a.app U.1).hom = (b.app U.1).hom :=
    congrArg CommRingCat.Hom.hom ht
  have eu : u.hom.hom.comp (a.app V.1).hom = (b.app V.1).hom :=
    congrArg CommRingCat.Hom.hom hu
  have mt : Ideal.map t.hom.hom (inversePower130 a d U n) = inversePower130 b d U n := by
    unfold inversePower130
    rw [Ideal.map_pow, Ideal.map_map, et]
  have mu : Ideal.map u.hom.hom (inversePower130 a d V n) = inversePower130 b d V n := by
    unfold inversePower130
    rw [Ideal.map_pow, Ideal.map_map, eu]
  let T := transitionIso132 t _ _ mt
  let L := transitionIso132 u _ _ mu
  have forward (x : A U) : inverseQuotient130 b d h n (T x) =
      L (inverseQuotient130 a d h n x) := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (Ideal.Quotient.mk (inversePower130 b d V n))
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom comm) z)
  refine ⟨T,L,forward,?_⟩
  intro y
  apply L.injective
  rw [L.apply_symm_apply, ← forward, T.apply_symm_apply]
end Cartier473
