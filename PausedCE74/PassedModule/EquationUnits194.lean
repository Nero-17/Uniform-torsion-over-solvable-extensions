import EquationRegular194
import StalkFamily158
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem equationUnits194 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    (∀ C ∈ irreducibleComponents X, ∃ x ∈ C, ∃ j, ∃ hx : x ∈ (U j).1,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
        ((X.presheaf.germ (U j).1 x hx).hom (chart_eval24 i j H)) ≠ 0) →
    ∀ (W : X.affineOpens),
      let T := {j // W ≤ U j}
      let s := fun j : T => chart_restrict26 i j.val W.1 j.property H
      ∃ u : T → T → Γ(X,W.1)ˣ,
        (∀ j k, s j = (u j k : Γ(X,W.1)) * s k) ∧
        (∀ j k l, u j l = u j k * u k l) ∧
        ∀ {Y : Scheme.{0}} (g : Y ⟶ X) (A : Y.Opens) (ha : A ≤ g ⁻¹ᵁ W.1),
          let r := (g.appLE W.1 A ha).hom
          let v := fun j k => Units.map r.toMonoidHom (u j k)
          (∀ j k, r (s j) = (v j k : Γ(Y,A)) * r (s k)) ∧
          (∀ j k l, v j l = v j k * v k l) ∧
          (∀ j, v j j = 1) ∧ (∀ j k, v k j = (v j k)⁻¹) := by
  intro U H power witness W T s
  have eq := equationRegular194 d i f N hN F a power witness W
  obtain ⟨u,⟨hu,coc,diag,inv⟩,_⟩ := stalkFamily158 ((d.ker.ideal W) ^ (2*N)) s
    (fun j => (eq j.val j.property).1) (fun j => (eq j.val j.property).2)
  refine ⟨u,hu,coc,?_⟩
  intro Y g A ha r v
  refine ⟨?_,?_,?_,?_⟩
  · intro j k
    rw [hu j k, map_mul]
    rfl
  · intro j k l
    exact (congrArg (Units.map r.toMonoidHom) (coc j k l)).trans (map_mul _ _ _)
  · intro j
    exact (congrArg (Units.map r.toMonoidHom) (diag j)).trans (map_one _)
  · intro j k
    exact (congrArg (Units.map r.toMonoidHom) (inv j k)).trans (map_inv _ _)
end Cartier473
