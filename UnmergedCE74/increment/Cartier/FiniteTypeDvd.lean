import InputDvd

open AlgebraicGeometry CategoryTheory

namespace Q473Plus.Effect.Payload
open HilbertGroup Atlas RankTables RankTables.StandardChart

/- Choose the finite test once on the ambient chart, before choosing
any smaller source chart. The same generators work on every restriction. -/
set_option backward.isDefEq.respectTransparency false in
theorem finite_type_chart_dvd_input {X P : Scheme.{0}} (i : X ⟶ P)
    (I : X.IdealSheafData) (H : P.IdealSheafData)
    {k : Type} [Field k] (p : P ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (U : P.affineOpens)
    (K : Ideal Γ(P, U)) (m : ℕ)
    (s : Γ(P, U)) (hs : H.ideal U = Ideal.span {s}) :
    ∃ g : Finset Γ(P, U),
      Ideal.span (↑g : Set Γ(P, U)) = K ^ (2 * level m) ∧
      ∀ (V : X.affineOpens) (h : V.1 ≤ i ⁻¹ᵁ U.1),
        I.ideal V = Ideal.map (i.appLE U.1 V.1 h).hom K →
        (∀ x ∈ g, (i.appLE U.1 V.1 h).hom s ∣ (i.appLE U.1 V.1 h).hom x) →
        s ∈ K ^ (2 * level m) ⊔ i.ker.ideal U →
        (I ^ (2 * level m)).ideal V = (H.comap i).ideal V := by
  let q := (p.appLE ⊤ U.1 le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  letI := q.toAlgebra
  haveI : Algebra.FiniteType k Γ(P, U) := by
    apply RingHom.finiteType_algebraMap.mp
    exact (p.finiteType_appLE (isAffineOpen_top _) U.2 le_top).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of k)).inv.hom
        (ConcreteCategory.bijective_of_isIso _).2)
  haveI := Algebra.FiniteType.isNoetherianRing k Γ(P, U)
  exact noetherian_chart_dvd_input i I H U K m s hs

end Q473Plus.Effect.Payload
