import Q473Plus.Effect.BettiDivision
import Q473Plus.Effect.DivisionField

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Variety Q473.ModelBridge Q473.PrimeBridge

theorem algebraic_of_division_card {X D : Type} [AddCommGroup X] [AddCommGroup D]
    (N : ℕ) (image : X →+ D) (imageInj : Function.Injective image)
    (fx : Finite ↥(division X N)) (fd : Finite ↥(division D N))
    (size : Nat.card ↥(division X N) = Nat.card ↥(division D N)) :
    ∀ y : D, N • y = 0 → ∃ x, image x = y := by
  letI := Fintype.ofFinite ↥(division X N)
  letI := Fintype.ofFinite ↥(division D N)
  let f : ↥(division X N) → ↥(division D N) := fun x => ⟨image x.val, by
    change N • image x.val = 0
    rw [← map_nsmul, show N • x.val = 0 from x.property, map_zero]⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (imageInj (congrArg Subtype.val h))
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    exact ⟨hf, by simpa only [Nat.card_eq_fintype_card] using size⟩
  intro y hy
  obtain ⟨x,hx⟩ := bij.2 ⟨y,hy⟩
  exact ⟨x.val,congrArg Subtype.val hx⟩

theorem algebraic_of_betti_division {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (analytic : GeometricUniformisation)
    {V U : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℝ U]
    (Λ : AddSubgroup V) (i : V →+ U) (inj : Function.Injective i)
    (N : ℕ) (hn : 0 < N)
    (t : ↥(division (V ⧸ Λ) N) ≃+ ↥(division A.Points N))
    (image : A.Points →+ (U ⧸ Λ.map i)) (imageInj : Function.Injective image) :
    ∀ y : U ⧸ Λ.map i, N • y = 0 → ∃ x, image x = y := by
  obtain ⟨ι,u,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 A
  letI : Finite ↥(division A.Points N) := (A.division_card_eq ι u N hn).1
  let e := t.symm.trans (bettiDivision Λ i inj N hn)
  exact algebraic_of_division_card N image imageInj inferInstance
    (Finite.of_injective e.symm e.symm.injective) (Nat.card_congr e.toEquiv)

end Q473Plus.Effect.RankTables
