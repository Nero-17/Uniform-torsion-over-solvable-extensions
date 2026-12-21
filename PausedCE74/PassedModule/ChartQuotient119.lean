import ChartModKernel115
open AlgebraicGeometry CategoryTheory
namespace Cartier473
variable {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    [IsClosedImmersion d] [IsClosedImmersion i]

set_option backward.isDefEq.respectTransparency false in
theorem chartQuotient119 (U : P.affineOpens) (n : ℕ) (t : Γ(P,U.1)) :
    let J := ((d ≫ i).ker.ideal U) ^ n ⊔ i.ker.ideal U
    let K := (RingHom.ker (d.app (i ⁻¹ᵁ U.1)).hom) ^ n
    (∀ a : Γ(P,U.1), t * a ∈ J → a ∈ J) ↔
      Function.Injective (fun x : Γ(X,i ⁻¹ᵁ U.1) ⧸ K =>
        Ideal.Quotient.mk K ((i.app U.1).hom t) * x) := by
  intro J K
  have eq (a b : Γ(P,U.1)) :=
    chartModEquation115 d i U n a b
  constructor
  · intro reg x y h
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, rfl⟩ := i.app_surjective U.1 U.2 u
    obtain ⟨b, rfl⟩ := i.app_surjective U.1 U.2 v
    apply (eq a b).mpr
    apply reg
    rw [mul_sub]
    apply (eq (t * a) (t * b)).mp
    simp only [map_mul]
    exact h
  · intro inj a ha
    have hm : t * a - 0 ∈ J := by rwa [sub_zero]
    have e := (eq (t * a) 0).mpr hm
    rw [map_mul, map_mul, map_zero, map_zero] at e
    have hz := (eq a 0).mp (inj (by
      dsimp only
      rw [map_zero, map_zero, mul_zero]
      exact e))
    rwa [sub_zero] at hz
end Cartier473
