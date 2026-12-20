import Legendre473PairLocalOnly

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem pair_refined_assembly
    (charts : Bool × Bool → pairOpenSource.left.Opens)
    (cover : (⨆ b, charts b) = ⊤)
    (I : Bool × Bool → Type)
    (U : ∀ b, I b → pairOpenSource.left.Opens)
    (refineCover : ∀ b, charts b ≤ ⨆ i, U b i)
    (f : ∀ b i, Over.mk ((U b i).ι ≫ pairOpenSource.hom) ⟶ fieldTarget)
    (eval : ∀ b i (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)) (a : (fieldSource L).left ⟶ (U b i).toScheme),
      a ≫ (U b i).ι = (prod.lift (fieldPoint p) (fieldPoint q)).left →
      a ≫ (f b i).left =
        (fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))).left) :
    ∃! plus : pairOpenSource ⟶ fieldTarget,
      (∀ b i, (U b i).ι ≫ plus.left = (f b i).left) ∧ ActualPairAddition plus := by
  let V : (Σ b, I b) → pairOpenSource.left.Opens := fun j => U j.1 j.2
  have hV : (⨆ j, V j) = ⊤ := by
    apply top_unique
    rw [← cover]
    refine iSup_le fun b => (refineCover b).trans ?_
    exact iSup_le fun i => le_iSup V ⟨b, i⟩
  obtain ⟨plus, ⟨hr, ha⟩, hu⟩ := pair_local_only V hV
    (fun j => f j.1 j.2) (fun j => eval j.1 j.2)
  refine ⟨plus, ⟨fun b i => hr ⟨b, i⟩, ha⟩, ?_⟩
  intro other ho
  exact hu other ⟨fun j => ho.1 j.1 j.2, ho.2⟩

end Q473.Legendre473
