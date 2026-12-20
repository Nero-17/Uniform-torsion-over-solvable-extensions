import Q473Plus.Surface.SexticJacobian
import PrescribedOddLayers

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact
open scoped commutatorElement Polynomial

open Filter Topology
open Classical
noncomputable section

def sexticOddSupport (a : Fin 6 → ℤ) : Prop :=
  ∃ A : AbelianVariety ℚ, isSexticJacobian (sextic a) A ∧ A.dim = 2 ∧
      ∃ (C : ∀ (l : ℕ) [Fact l.Prime], LayerCoordinates l (Fin 4) A.Points)
        (polar : ∀ (l : ℕ) [Fact l.Prime],
          (LayerCoordinates.representation (Gal ℚ) (C l)).range ≤ standardFour ℤ_[l]),
      (fourRepresentation A C polar).range.index = 2 ∧
      (adelicFourDual.toMonoidHom.comp (fourRepresentation A C polar)).range.index = 2 ∧
      (∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ Odd p) →
        ∀ U : ∀ p, Subgroup (fourFactor p), (∀ p ∈ s, IsOpen (U p : Set (fourFactor p))) →
        (∀ p ∈ s, ProPrimeTower p (U p)) →
        ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ E ∧
          (∀ p ∈ s, E.fixingSubgroup.map ((Pi.evalMonoidHom fourFactor p).comp
            (adelicFourDual.toMonoidHom.comp (fourRepresentation A C polar))) = U p) ∧
          ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
            ∀ (h : ℕ) (x : torsionOver B.variety (solvableLayer ↥E h)),
              ∀ p : ℕ, p.Prime → p ∣ addOrderOf x → p ∈ s)

theorem sexticOddSupport_iff (a : Fin 6 → ℤ) :
    sexticOddSupport a ↔ indexedSextic isSexticJacobian a := by
  constructor
  · rintro ⟨A,hA,dim,C,polar,image,_,_⟩
    exact ⟨A,hA,dim,C,polar,image⟩
  rintro ⟨A,hA,dim,C,polar,image⟩
  refine ⟨A,hA,dim,C,polar,image,(adelic_four_dual_index _).trans image,?_⟩
  intro s odd U op pro
  obtain ⟨E,fin,images,nf,B,away⟩ := prescribed_odd_layers A C polar image s odd U op pro
  refine ⟨E,fin,images,nf,B,?_⟩
  intro h x p hp hd
  by_contra out
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := hd
  have pos : 0 < addOrderOf x := by
    obtain ⟨n, hn, he⟩ := x.property.2
    exact Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero
      (show n • x = 0 from Subtype.ext he)) hn
  have killed : p • (k • x) = 0 := by
    rw [← mul_smul, ← hk, addOrderOf_nsmul_eq_zero]
  have eq := away h p out (k • x) killed
  have kp : 0 < k := Nat.pos_of_ne_zero (by intro z; simp [hk,z] at pos)
  have small := Nat.le_of_dvd kp (addOrderOf_dvd_of_nsmul_eq_zero eq)
  rw [hk] at small
  exact (Nat.not_lt_of_ge small) (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt kp)

theorem sextic_odd_support_density (density : sexticDensity isSexticJacobian) :
    Tendsto (fun B : ℕ =>
      (((sexticBox B).filter sexticOddSupport).card : ℝ) / (sexticBox B).card)
      atTop (𝓝 1) := by
  have eq : sexticOddSupport = indexedSextic isSexticJacobian :=
    funext fun a => propext (sexticOddSupport_iff a)
  simp only [eq]
  exact density

end
end Q473Plus.Surface

