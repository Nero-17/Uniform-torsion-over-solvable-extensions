import GermExt04

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem fixedGroupCartier05 {A S P : Scheme.{0}} (h : A ⟶ S)
    {L : Type} [Field L] (b : Spec (.of L) ⟶ S)
    [Smooth (pullback.snd h b)]
    (i : (pullback h b : Scheme.{0}) ⟶ P) (I : ((pullback h b : Scheme.{0})).IdealSheafData)
    (H : P.IdealSheafData) (N : ℕ) (hN : 0 < N)
    {ι κ : Type*} (U : ι → ((pullback h b : Scheme.{0})).affineOpens)
    (cover : ∀ x : (pullback h b : Scheme.{0}), ∃ j, x ∈ (U j).1)
    (V : κ → P.affineOpens) (ambient : ∀ y : P, ∃ k, y ∈ (V k).1)
    (s : ∀ k, Γ(P, (V k).1))
    (eqs : ∀ k, H.ideal (V k) = Ideal.span {s k})
    (tests : ∀ j, ∃ k, ∃ hv : (U j).1 ≤ i ⁻¹ᵁ (V k).1,
      (I.ideal (U j)) ^ (2 * N) =
        Ideal.span {(i.appLE (V k).1 (U j).1 hv).hom (s k)})
    (avoids : ∀ C ∈ irreducibleComponents ((pullback h b : Scheme.{0})),
      ¬ C ⊆ ((H.comap i).support : Set ((pullback h b : Scheme.{0}))))
    (p : (pullback h b : Scheme.{0})) (W : ((pullback h b : Scheme.{0})).affineOpens) (hp : p ∈ W.1) :
    ∃ a : ((pullback h b : Scheme.{0})).presheaf.stalk p,
      Ideal.map (((pullback h b : Scheme.{0})).presheaf.germ W.1 p hp).hom (I.ideal W) =
        Ideal.span {a} ∧
      Function.Injective (fun t : ((pullback h b : Scheme.{0})).presheaf.stalk p => a * t) := by
  have power : I ^ (2 * N) = H.comap i := by
    apply fixedGroupPower04 h b i I H N U cover
    intro j
    obtain ⟨k, hv, ht⟩ := tests j
    exact ⟨V k, hv, s k, eqs k, ht⟩
  refine pullback_power_cartier (pullback.snd h b) i I H N hN power avoids ?_ p W hp
  intro y
  obtain ⟨k, hk⟩ := ambient y
  exact ⟨V k, hk, s k, eqs k⟩

end Cartier473

