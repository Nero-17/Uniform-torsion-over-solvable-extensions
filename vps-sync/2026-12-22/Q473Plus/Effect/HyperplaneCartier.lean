import Q473Plus.Effect.CartierOpen
import Q473Plus.Effect.EffectiveCartier
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {X : Scheme.{0}} [IsIntegral X] (I : X.IdealSheafData) {n : ℕ}

omit [IsIntegral X] in
theorem hyperplane_ideal_ne (U : X.affineOpens) (a : Γ(X,U.1)) (ha : a ≠ 0)
    (hn : 0 < n) (h : I.ideal U ^ n = Ideal.span {a}) : I ≠ ⊥ := by
  intro hi
  rw [hi] at h
  change (⊥ : Ideal Γ(X,U.1)) ^ n = _ at h
  rw [Ideal.zero_eq_bot.symm, zero_pow hn.ne', Ideal.zero_eq_bot] at h
  exact ha (Ideal.span_singleton_eq_bot.mp h.symm)

set_option backward.isDefEq.respectTransparency false in
theorem hyperplane_cartier_chart (U : X.affineOpens) (a : Γ(X,U.1)) (ha : a ≠ 0)
    (hn : 0 < n) (h : I.ideal U ^ n = Ideal.span {a}) (z : X) (hz : z ∈ U.1) :
    ∃ V : X.affineOpens, V ≤ U ∧ z ∈ V.1 ∧ ∃ t : Γ(X,V.1),
      I.ideal V = Ideal.span {t} ∧ IsRegular t ∧
      ∃ e : Γ(X,V.1) ≃ₗ[Γ(X,V.1)] I.ideal V, ∀ b, (e b : Γ(X,V.1)) = b * t := by
  have : Nonempty U.1 := ⟨⟨z,hz⟩⟩
  obtain ⟨u,hu,x,_,_,he⟩ := cartier_root_neighborhood hn
    (mem_nonZeroDivisors_iff_ne_zero.mpr ha) h (U.2.primeIdealOf ⟨z,hz⟩).asIdeal
  let V := X.affineBasicOpen (U := U) u
  have hv : z ∈ V.1 := (U.2.mem_basicOpen_iff_notMem_primeIdealOf ⟨z,hz⟩ u).mpr hu
  have : Nonempty V.1 := ⟨⟨z,hv⟩⟩
  have hvu : V ≤ U := X.affineBasicOpen_le u
  let r := (X.presheaf.map (homOfLE (show V.1 ≤ U.1 from hvu)).op).hom
  have hr : IsUnit (r u) := X.toRingedSpace.isUnit_res_basicOpen u
  let l : Localization.Away u →+* Γ(X,V.1) := IsLocalization.Away.lift u hr
  have hl := congrArg (Ideal.map l) he
  unfold l at hl
  rw [Ideal.map_map, IsLocalization.Away.lift_comp, Ideal.map_span, Set.image_singleton,
    IsLocalization.Away.lift_eq] at hl
  have ht : I.ideal V = Ideal.span {r x} := (I.map_ideal hvu).symm.trans hl
  exact ⟨V,hvu,hv,r x,ht,cartier_chart I (hyperplane_ideal_ne I U a ha hn h) V _ ht⟩

theorem hyperplane_cartier_cover {ι : Type} (U : ι → X.affineOpens)
    (a : ∀ i, Γ(X,(U i).1))
    (ha : ∃ i, a i ≠ 0) (hn : 0 < n)
    (h : ∀ i, I.ideal (U i) ^ n = Ideal.span {a i}) (i : ι) (z : X) (hz : z ∈ (U i).1) :
    ∃ V : X.affineOpens, V ≤ U i ∧ z ∈ V.1 ∧ ∃ t : Γ(X,V.1),
      I.ideal V = Ideal.span {t} ∧ IsRegular t ∧
      ∃ e : Γ(X,V.1) ≃ₗ[Γ(X,V.1)] I.ideal V, ∀ b, (e b : Γ(X,V.1)) = b * t := by
  obtain ⟨j,hj⟩ := ha
  have : Nonempty (U i).1 := ⟨⟨z,hz⟩⟩
  have hne : a i ≠ 0 := by
    intro he
    have hp := h i
    rw [he, Ideal.span_singleton_eq_bot.mpr rfl, ← Ideal.zero_eq_bot] at hp
    have hzero : I.ideal (U i) = 0 := by
      apply le_antisymm _ bot_le
      intro x hx
      change x = 0
      exact eq_zero_of_pow_eq_zero (show x ^ n = 0 from
        (show x ^ n ∈ (0 : Ideal Γ(X,(U i).1)) by rw [← hp]; exact Ideal.pow_mem_pow hx n))
    exact ideal_nonzero_chart I (hyperplane_ideal_ne I (U j) (a j) hj hn (h j)) (U i) hzero
  exact hyperplane_cartier_chart I (U i) (a i) hne hn (h i) z hz
end Q473Plus.Effect.Payload
