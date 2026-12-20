import Mathlib

open Set

namespace Q473Plus.Cad

variable {k P : Type} [Field k] [Field P] [Algebra k P]
  {D : Type*} [Group D] {n : ℕ}

/-- Clearing a denominator by its distinct translates works even if the
group is infinite. No averaging or hypothesis on the characteristic enters. -/
theorem fixed_descent (σ : D →* (P ≃ₐ[k] P)) (U : Subgroup D)
    (B : Subalgebra k P) [IsFractionRing B P] (ξ : Fin n → P)
    (stable : ∀ g ∈ U, ∀ b ∈ B, σ g b ∈ B)
    (finiteOrbit : ∀ b ∈ B, (Set.range fun g : U => σ g.val b).Finite)
    (invariantRing : ∀ b ∈ B, (∀ g ∈ U, σ g b = b) → b ∈ Algebra.adjoin k (Set.range ξ))
    (z : P) (hz : ∀ g ∈ U, σ g z = z) :
    z ∈ IntermediateField.adjoin k (Set.range ξ) := by
  classical
  by_cases hzero : z = 0
  · rw [hzero]
    exact zero_mem _
  obtain ⟨a,b,_,eq⟩ := IsFractionRing.div_surjective B z
  symm at eq
  change z = (a : P) / (b : P) at eq
  have nz : (b : P) ≠ 0 := by
    intro e
    exact hzero (by rw [eq,e,div_zero])
  let s := (finiteOrbit b b.property).toFinset
  have mem (x : P) : x ∈ s ↔ ∃ g : U, σ g.val b = x :=
    Set.Finite.mem_toFinset _
  have hb : (b : P) ∈ s := (mem _).mpr ⟨1,by simp⟩
  have hs : ∀ x ∈ s, x ∈ B := by
    intro x hx
    obtain ⟨g,rfl⟩ := (mem x).mp hx
    exact stable g.val g.property b b.property
  have perm (g : D) (hg : g ∈ U) (x : P) (hx : x ∈ s) : σ g x ∈ s := by
    obtain ⟨h,rfl⟩ := (mem x).mp hx
    exact (mem _).mpr ⟨⟨g * h.val,U.mul_mem hg h.property⟩,by
      change σ (g * h.val) b = _
      rw [map_mul]; rfl⟩
  let d := ∏ x ∈ s, x
  have hd : d ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro x hx
    obtain ⟨g,rfl⟩ := (mem x).mp hx
    exact fun h => nz ((σ g.val).injective (h.trans (map_zero (σ g.val)).symm))
  have fixed (g : D) (hg : g ∈ U) : σ g d = d := by
    unfold d
    rw [map_prod]
    refine Finset.prod_bij (fun x _ => σ g x) (perm g hg) ?_ ?_ (fun _ _ => rfl)
    · exact fun _ _ _ _ e => (σ g).injective e
    · intro y hy
      refine ⟨σ g⁻¹ y, perm g⁻¹ (U.inv_mem hg) y hy, ?_⟩
      change (σ g * σ g⁻¹) y = y
      rw [← map_mul,mul_inv_cancel,map_one]; rfl
  have denominator : d ∈ B := B.prod_mem hs
  have numerator : z * d ∈ B := by
    unfold d
    rw [← Finset.mul_prod_erase s (fun x => x) hb, ← mul_assoc,
      (eq_div_iff nz).mp eq]
    exact B.mul_mem a.property (B.prod_mem fun x hx => hs x (Finset.mem_of_mem_erase hx))
  have sub : Algebra.adjoin k (Set.range ξ) ≤
      (IntermediateField.adjoin k (Set.range ξ)).toSubalgebra :=
    Algebra.adjoin_le (IntermediateField.subset_adjoin k _)
  have num := sub (invariantRing _ numerator (fun g hg => by
    rw [map_mul,hz g hg,fixed g hg]))
  have den := sub (invariantRing _ denominator fixed)
  simpa only [mul_div_cancel_right₀ _ hd] using
    (IntermediateField.adjoin k (Set.range ξ)).div_mem num den

theorem compact_fixed_descent [TopologicalSpace D] [TopologicalSpace P] [DiscreteTopology P]
    (σ : D →* (P ≃ₐ[k] P)) (U : Subgroup D) [CompactSpace U]
    (B : Subalgebra k P) [IsFractionRing B P] (ξ : Fin n → P)
    (stable : ∀ g ∈ U, ∀ b ∈ B, σ g b ∈ B)
    (cont : ∀ b ∈ B, Continuous fun g : U => σ g.val b)
    (invariantRing : ∀ b ∈ B, (∀ g ∈ U, σ g b = b) → b ∈ Algebra.adjoin k (Set.range ξ))
    (z : P) (hz : ∀ g ∈ U, σ g z = z) :
    z ∈ IntermediateField.adjoin k (Set.range ξ) :=
  fixed_descent σ U B ξ stable (fun b hb => (isCompact_range (cont b hb)).finite_of_discrete)
    invariantRing z hz

end Q473Plus.Cad
namespace Q473Plus.Cad

open MvPolynomial

/-- Coordinates on the affine quotient, pulled into the tower field.
The only invariant-ring hypothesis concerns regular functions. -/
theorem fixed_coordinate_descent {k P S : Type} [Field k] [Field P] [Algebra k P]
    [CommRing S] [Algebra k S] {D : Type*} [Group D] {n : ℕ}
    (σ : D →* (P ≃ₐ[k] P)) (U : Subgroup D)
    (B : Subalgebra k P) [IsFractionRing B P] (a : Fin n → S)
    (ι : S →ₐ[k] P) (gen : Algebra.adjoin k (Set.range a) = ⊤)
    (stable : ∀ g ∈ U, ∀ b ∈ B, σ g b ∈ B)
    (finiteOrbit : ∀ b ∈ B, (Set.range fun g : U => σ g.val b).Finite)
    (quotientRing : ∀ b ∈ B, (∀ g ∈ U, σ g b = b) → b ∈ ι.range)
    (z : P) (hz : ∀ g ∈ U, σ g z = z) :
    z ∈ IntermediateField.adjoin k (Set.range fun i => ι (a i)) := by
  refine fixed_descent σ U B _ stable finiteOrbit ?_ z hz
  intro b hb fixed
  obtain ⟨s,rfl⟩ := quotientRing b hb fixed
  have h : s ∈ Algebra.adjoin k (Set.range a) := by rw [gen]; trivial
  rw [Algebra.adjoin_range_eq_range_aeval] at h ⊢
  obtain ⟨q,rfl⟩ := h
  have e : ι.comp (aeval a) = aeval (fun i => ι (a i)) := by
    ext i
    simp
  exact ⟨q,(DFunLike.congr_fun e q).symm⟩

end Q473Plus.Cad

