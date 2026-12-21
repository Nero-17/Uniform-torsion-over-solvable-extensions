import Q473VolumeMatchedJointEquiv
import Q473VolumeTaggedRayUpper
open Filter Module Polynomial Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem volumeAtlasJointPowerUpper {I C : Type} {R : I → Type}
    [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)] [∀ i, IsDomain (R i)]
    {A : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    (chart : ∀ k i, A k →ₗ[ℂ] R i) (x : ∀ i, R i) (n : I → ℕ)
    (tag : I → Option C) (marked : Finset C)
    (e d : C → ℕ) (r : ℕ) (q : Polynomial ℝ) (m : ℕ → ℕ)
    (B : ∀ k, BoundaryAtlas (chart k) (fun i => x i ^ n i) (m k))
    [∀ k, FiniteDimensional ℂ (B k).sections]
    (thickness : ∀ c ∈ marked, ∀ i, tag i = some c → n i = e c)
    (outside : ∀ i, (¬∃ c : ↥marked, tag i = some c.val) → IsUnit (x i))
    (err : ↥marked → ℕ → Polynomial ℝ)
    (branch : ∀ c : ↥marked,
      (∑ j ∈ Finset.range (e c.val), err c j).degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop,
        (finrank ℂ (LinearMap.range (volumeMarkedPowerProjection (B k).sections tag
          (fun i => Ideal.Quotient.mk (Ideal.span ({x i ^ n i} : Set (R i))) (x i)) e c.val)) : ℝ) ≤
          (e c.val : ℝ) * d c.val * q.eval (m k : ℝ) +
            (∑ j ∈ Finset.range (e c.val), err c j).eval (m k : ℝ)) :
    ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (LinearMap.range (LinearMap.pi fun c : ↥marked =>
        volumeMarkedPowerProjection (B k).sections tag
          (fun i => Ideal.Quotient.mk (Ideal.span ({x i ^ n i} : Set (R i))) (x i)) e c.val)) : ℝ) ≤
        (finrank ℂ (B k).sections : ℝ) ∧ (finrank ℂ (B k).sections : ℝ) ≤
        ((∑ c ∈ marked, e c * d c : ℕ) : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ) := by
  let y := fun i => Ideal.Quotient.mk (Ideal.span ({x i ^ n i} : Set (R i))) (x i)
  have nil : ∀ c ∈ marked, ∀ i, tag i = some c → y i ^ e c = 0 := by
    intro c hc i hi
    rw [← thickness c hc i hi]
    exact volumeAtlasPowerNil x (n i) i
  have off : ∀ k (a : (B k).sections) i, (¬∃ c : ↥marked, tag i = some c.val) → a.val i = 0 := by
    intro k a i hi
    by_contra hn
    exact hi (volumeAtlasMarkedSupport (B k) tag marked
      (fun j hj => (outside j hj).pow (n j)) a i hn)
  suffices hu : ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (B k).sections : ℝ) ≤
        ((∑ c ∈ marked, e c * d c : ℕ) : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ) by
    obtain ⟨E, hd, hu'⟩ := hu
    refine ⟨E, hd, ?_⟩
    filter_upwards [hu'] with k hk
    refine ⟨?_, hk⟩
    rw [(volumeMarkedJointEquiv (B k).sections tag y e marked nil).finrank_eq]
    exact_mod_cast (LinearMap.pi (fun c : ↥marked =>
      volumeBranchRestriction (B k).sections tag c.val)).finrank_range_le
  refine volume_tagged_ray_upper (fun k => (B k).sections) tag marked e d r q m off err ?_
  · intro c
    refine ⟨(branch c).1, ?_⟩
    filter_upwards [(branch c).2] with k hk
    have hp := (volumeMarkedPowerProjection (B k).sections tag y e c.val).finrank_range_add_finrank_ker
    rw [volumeMarkedPowerKernel (B k).sections tag y e c.val (nil c.val c.property)] at hp
    have eq := Nat.add_right_cancel (hp.trans
      (volumeBranchRestriction (B k).sections tag c.val).finrank_range_add_finrank_ker.symm)
    rw [← eq]
    exact hk

end Q473Plus.Cad
