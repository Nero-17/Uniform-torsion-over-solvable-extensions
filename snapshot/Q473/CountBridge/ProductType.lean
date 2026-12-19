import Q473.CountBridge.GeneralType
import Q473.CountBridge.IntegralImage
import Q473.CountBridge.PointMono

/-! # Passing the geometric general-type criterion to finite products

The geometric input on the target is tested only on closed integral
subvarieties of each geometric base change. Addition of Kodaira dimension
over a general-type base is isolated as a separate input.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Q473.CountBridge

/-- The general-type case of the addition theorem. In this form the
hypothesis on geometric fibres is required even on each integral closed
subvariety. The base and the source need not be proper. -/
def GeneralTypeAddition : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L]
    (T I : Scheme.{0}) (τ : T ⟶ ptSpec L) (i : I ⟶ ptSpec L)
    (f : T ⟶ I), f ≫ i = τ → IsDominant f →
    IsIntegral T → LocallyOfFiniteType τ → QuasiCompact τ → IsSeparated τ →
    IsIntegral I → LocallyOfFiniteType i → QuasiCompact i → IsSeparated i →
    generalTypeTest L I i →
    (onParameters f i Set.univ).goodFibers generalTypeTest →
    0 < topologicalKrullDim T → GeneralType τ

variable {k : Type} [Field k] {Y : Scheme.{0}}

/-- The conclusion needed from high-level hyperbolicity concerns single
copies of the moduli space. -/
def GeometricGeneralType (y : Y ⟶ ptSpec k) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (b : ptSpec L ⟶ ptSpec k)
    (I : Scheme.{0}) (i : I ⟶ pullback y b),
    IsClosedImmersion i → IsIntegral I → 0 < topologicalKrullDim I →
    GeneralType (i ≫ pullback.snd y b)

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 800000 in
theorem GeometricGeneralType.test_fin [CharZero k]
    {y : Y ⟶ ptSpec k} [LocallyOfFiniteType y] [QuasiCompact y] [IsSeparated y]
    (hg : GeometricGeneralType y) (add : GeneralTypeAddition) (n : ℕ) :
    ∀ (L : Type) [Field L] [IsAlgClosed L] (b : ptSpec L ⟶ ptSpec k)
      (T : Scheme.{0}) (τ : T ⟶ ptSpec L) (xs : Fin n → (T ⟶ Y)),
      (∀ i, xs i ≫ y = τ ≫ b) →
      (∀ {U : Scheme.{0}} (f g : U ⟶ T), f ≫ τ = g ≫ τ →
        (∀ i, f ≫ xs i = g ≫ xs i) → f = g) →
      generalTypeTest L T τ := by
  induction n with
  | zero =>
    intro L _ _ b T τ xs _ hmono _ _ _ _ hpos
    have : Mono τ := ⟨fun f g h => hmono f g h (fun a => Fin.elim0 a)⟩
    exact (not_positive_of_mono_to_field τ hpos).elim
  | succ n ih =>
    intro L _ _ b T τ xs hxs hmono ht hft hqc hsep hpos
    let : Algebra k L := (Spec.homEquiv b).hom.toAlgebra
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
    let p : T ⟶ pullback y b := pullback.lift (xs 0) τ (hxs 0)
    have hfst : p ≫ pullback.fst y b = xs 0 := pullback.lift_fst _ _ _
    have hsnd : p ≫ pullback.snd y b = τ := pullback.lift_snd _ _ _
    obtain ⟨hI, hclosed, _, hdom, hproj, hτ, hsepi, hqci, hfti⟩ :=
      integralImage τ (pullback.snd y b) p hsnd
    apply add L T p.image τ (p.imageι ≫ pullback.snd y b) p.toImage hτ hdom
      ht hft hqc hsep hI hfti hqci hsepi _ _ hpos
    · intro _ _ _ _ hi
      exact hg L b p.image p.imageι hclosed hI hi
    · dsimp only [Problem.goodFibers, onParameters]
      intro K _ _ a _ U σ j hj _ hjoint
      have htj : j ≫ τ = σ ≫ a ≫ p.imageι ≫ pullback.snd y b := by
        rw [← hτ, ← Category.assoc, hj, Category.assoc]
      have hzero : j ≫ xs 0 = σ ≫ a ≫ p.imageι ≫ pullback.fst y b := by
        have hproj0 : p.toImage ≫ p.imageι ≫ pullback.fst y b = xs 0 := by
          rw [← Category.assoc, hproj, hfst]
        rw [← hproj0, ← Category.assoc j, hj, Category.assoc]
      refine ih K (a ≫ (p.imageι ≫ pullback.snd y b) ≫ b) U σ
        (fun i => j ≫ xs i.succ) ?_ ?_
      · intro i
        rw [Category.assoc, hxs, ← Category.assoc j, htj]
        simp only [Category.assoc]
      · intro W u v huv hall
        apply hjoint u v _ huv
        apply hmono
        · rw [Category.assoc, Category.assoc, htj]
          simp only [← Category.assoc, huv]
        · intro i
          refine Fin.cases ?_ (fun a => ?_) i
          · rw [Category.assoc, Category.assoc, hzero]
            simp only [← Category.assoc, huv]
          · simpa only [Category.assoc] using hall a

theorem GeometricGeneralType.test [CharZero k]
    {y : Y ⟶ ptSpec k} [LocallyOfFiniteType y] [QuasiCompact y] [IsSeparated y]
    (hg : GeometricGeneralType y) (add : GeneralTypeAddition)
    {L : Type} [Field L] [IsAlgClosed L] (b : ptSpec L ⟶ ptSpec k)
    {T : Scheme.{0}} (τ : T ⟶ ptSpec L) {ι : Type} [Finite ι]
    (xs : ι → (T ⟶ Y)) (hxs : ∀ i, xs i ≫ y = τ ≫ b)
    (hmono : ∀ {U : Scheme.{0}} (f g : U ⟶ T), f ≫ τ = g ≫ τ →
      (∀ i, f ≫ xs i = g ≫ xs i) → f = g) :
    generalTypeTest L T τ := by
  let : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine hg.test_fin add _ L b T τ (xs ∘ e.symm) (fun i => hxs _) ?_
  intro W u v h huv
  apply hmono u v h
  intro i
  simpa only [Function.comp_apply, e.symm_apply_apply] using huv (e i)

end Q473.CountBridge
