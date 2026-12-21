import EquationUnits194
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem equationCocycle195 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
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
      ∀ {Y : Scheme.{0}} (g : Y ⟶ X) (A : Y.Opens) (ha : A ≤ g ⁻¹ᵁ W.1),
        let r := (g.appLE W.1 A ha).hom
        ∀ n : ℕ, ∃ v : T → T → Γ(Y,A)ˣ,
          (∀ j k, r (s j) ^ n = (v j k : Γ(Y,A)) * r (s k) ^ n) ∧
          (∀ j k l, v j l = v j k * v k l) ∧
          (∀ j k, Ideal.span ({r (s j) ^ n} : Set Γ(Y,A)) =
            Ideal.span ({r (s k) ^ n} : Set Γ(Y,A))) := by
  intro U H power witness W T s Y g A ha r n
  obtain ⟨u,_,_,pull⟩ := equationUnits194 d i f N hN F a power witness W
  obtain ⟨eq,coc,_,_⟩ := pull g A ha
  let v := fun j k => Units.map r.toMonoidHom (u j k)
  have h (j k : T) : r (s j) ^ n = ((v j k ^ n : Γ(Y,A)ˣ) : Γ(Y,A)) * r (s k) ^ n := by
    have e : r (s j) = (v j k : Γ(Y,A)) * r (s k) := eq j k
    rw [e, mul_pow]
    rfl
  refine ⟨fun j k => v j k ^ n,h,?_,?_⟩
  · intro j k l
    exact (congrArg (fun x : Γ(Y,A)ˣ => x ^ n) (coc j k l)).trans (mul_pow _ _ _)
  · intro j k
    have le (b c : T) : Ideal.span ({r (s b) ^ n} : Set Γ(Y,A)) ≤
        Ideal.span ({r (s c) ^ n} : Set Γ(Y,A)) := by
      apply Ideal.span_le.mpr
      intro z hz
      rw [Set.mem_singleton_iff.mp hz,h b c]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    exact le_antisymm (le j k) (le k j)
end Cartier473
