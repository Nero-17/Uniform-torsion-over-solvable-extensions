import Legendre473ChartPairPullback
import Legendre473PairLocalOnly

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false

abbrev mixedChartSwap (b : Bool) :=
  pullbackSymmetry (chartPairBase b) (chartPairBase (!b))

def swappedMixedCover (b : Bool) :
    (pullback (chartPairBase (!b)) (chartPairBase b)).OpenCover := by
  let U := chartPairPullbackCover b (!b)
  let e := mixedChartSwap b
  refine { I₀ := U.I₀, X := U.X, f := fun i => U.f i ≫ e.hom, mem₀ := ?_ }
  rw [Scheme.presieve₀_mem_precoverage_iff]
  refine ⟨?_, fun i => inferInstanceAs (IsOpenImmersion (U.f i ≫ e.hom))⟩
  intro z
  obtain ⟨i, w, hw⟩ := U.exists_eq (e.inv z)
  have hw' : U.f i w = e.inv z := by first | exact hw | exact hw.symm
  refine ⟨i, w, ?_⟩
  change e.hom (U.f i w) = z
  rw [hw', ← Scheme.Hom.comp_apply, e.inv_hom_id] <;> rfl

def pairFactorSwap : pairOpenSource ⟶ pairOpenSource :=
  prod.lift prod.snd prod.fst

theorem pairFactorSwap_lift {T : Over (Spec (CommRingCat.of ℚ))}
    (p q : T ⟶ fieldTarget) :
    prod.lift p q ≫ pairFactorSwap = prod.lift q p := by
  apply prod.hom_ext <;> simp [pairFactorSwap]

theorem mixed_field_transfer {W : Scheme.{0}} (a : W ⟶ pairOpenSource.left)
    (f : W ⟶ fieldTarget.left)
    (eval : ∀ (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
      (p q : Option (FinitePoint L)) (u : (fieldSource L).left ⟶ W),
      u ≫ a = (prod.lift (fieldPoint p) (fieldPoint q)).left →
      u ≫ f = (fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))).left)
    (L : Type) [Field L] [Algebra ℚ L] [CharZero L]
    (p q : Option (FinitePoint L)) (u : (fieldSource L).left ⟶ W)
    (hu : u ≫ a ≫ pairFactorSwap.left = (prod.lift (fieldPoint p) (fieldPoint q)).left) :
    u ≫ f = (fieldPoint ((pointEquiv L).symm (pointEquiv L p + pointEquiv L q))).left := by
  have inv : pairFactorSwap ≫ pairFactorSwap = 𝟙 pairOpenSource := by
    apply prod.hom_ext <;> simp [pairFactorSwap]
  have inv' : pairFactorSwap.left ≫ pairFactorSwap.left = 𝟙 pairOpenSource.left :=
    congrArg (fun g : pairOpenSource ⟶ pairOpenSource => g.left) inv
  have h := congrArg (fun g => g ≫ pairFactorSwap.left) hu
  dsimp only at h
  rw [Category.assoc, Category.assoc, inv', Category.comp_id] at h
  have hswap := congrArg (fun g : fieldSource L ⟶ pairOpenSource => g.left)
    (pairFactorSwap_lift (fieldPoint p) (fieldPoint q))
  rw [add_comm]
  exact eval L q p u (h.trans hswap)

end Q473.Legendre473
