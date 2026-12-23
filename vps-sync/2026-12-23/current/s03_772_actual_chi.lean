import s03_772_pi_factor
import s03_772_dual_fixed_image

namespace Q473Plus.Surface.Actual772
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open Reduce772
noncomputable section

def single772 {p : ℕ} (U : Subgroup (fourFactor p)) : U →* ∀ i, fourFactor i where
  toFun x := Pi.mulSingle p x.val
  map_one' := by
    funext i
    by_cases h : i = p
    · subst i
      simp
    · simp [Pi.mulSingle_eq_of_ne h]
  map_mul' x y := by
    funext i
    by_cases h : i = p
    · subst i
      simp
    · simp [Pi.mulSingle_eq_of_ne h]

theorem continuous_single772 {p : ℕ} (U : Subgroup (fourFactor p)) :
    Continuous (single772 U) := by
  apply continuous_pi
  intro i
  by_cases h : i = p
  · subst i
    simpa [single772] using (continuous_subtype_val : Continuous (fun x : U => x.val))
  · have e : (fun x : U => single772 U x i) = (fun _ => (1 : fourFactor i)) := by
      funext x
      exact Pi.mulSingle_eq_of_ne h _
    rw [e]
    exact continuous_const

set_option maxHeartbeats 1500000 in
theorem actual_chi {K : Type} [Field K] [NumberField K]
    (ρ : Gal K →* ∀ p, fourFactor p) (cont : Continuous ρ) (image : ρ.range.index = 2)
    (S : Finset ℕ) (odd : ∀ p ∈ S, p.Prime ∧ Odd p)
    (U : ∀ p, Subgroup (fourFactor p)) (op : ∀ p ∈ S, IsOpen (U p : Set (fourFactor p)))
    (pro : ∀ p ∈ S, ∀ (G : Type) [Group G] [Finite G] [TopologicalSpace G]
      [DiscreteTopology G] (q : U p →* G), Continuous q → Function.Surjective q → IsPGroup p G) :
    ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (χ : (∀ i, fourFactor i) →* D),
      DiscreteTopology D ∧ Nat.card D = 2 ∧ Continuous χ ∧ Function.Surjective χ ∧
      χ.ker = ρ.range ∧
      (∀ p ∈ S, ∀ x ∈ U p, χ (Pi.mulSingle p x) = 1) ∧
      (∀ (p : ℕ) (hp : p ∈ S), letI : Fact p.Prime := ⟨(odd p hp).1⟩
        ∃ n, ∃ g : (red (A (U p)) n).range →* D,
          χ.comp (single772 (U p)) = g.comp (π (U p) n) ∧ g = 1) := by
  letI : ρ.range.Normal := Subgroup.normal_of_index_eq_two image
  letI : ρ.range.FiniteIndex := ⟨by rw [image]; decide⟩
  letI : CompactSpace (Gal K) := inferInstanceAs
    (CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  have hc : IsClosed (ρ.range : Set (∀ i, fourFactor i)) := (isCompact_range cont).isClosed
  have ho := ρ.range.isOpen_of_isClosed_of_finiteIndex hc
  let D := (∀ i, fourFactor i) ⧸ ρ.range
  letI : DiscreteTopology D := QuotientGroup.discreteTopology ho
  let χ := QuotientGroup.mk' ρ.range
  have hd : Nat.card D = 2 := image
  have ct : Continuous χ := QuotientGroup.continuous_mk
  have localFact (p : ℕ) (hp : p ∈ S) :
      letI : Fact p.Prime := ⟨(odd p hp).1⟩
      ∃ n, ∃ g : (red (A (U p)) n).range →* D,
        χ.comp (single772 (U p)) = g.comp (π (U p) n) ∧ g = 1 ∧
        χ.comp (single772 (U p)) = 1 := by
    letI : Fact p.Prime := ⟨(odd p hp).1⟩
    obtain ⟨n,g,hg,_,hg1,h1⟩ := pi_factor_two (U p) (odd p hp).2 (op p hp) (pro p hp)
      (χ.comp (single772 (U p))) (ct.comp (continuous_single772 (U p))) hd
    exact ⟨n,g,hg,hg1,h1⟩
  refine ⟨D, inferInstance, inferInstance, χ, inferInstance, hd, ct,
    QuotientGroup.mk'_surjective _, QuotientGroup.ker_mk' _, ?_, ?_⟩
  · intro p hp x hx
    obtain ⟨_,_,_,_,h⟩ := localFact p hp
    exact DFunLike.congr_fun h (⟨x,hx⟩ : U p)
  · intro p hp
    obtain ⟨n,g,hg,hg1,_⟩ := localFact p hp
    exact ⟨n,g,hg,hg1⟩

#print axioms actual_chi
end
end Q473Plus.Surface.Actual772
