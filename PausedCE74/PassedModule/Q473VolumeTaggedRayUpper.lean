import Q473VolumeJointImageUpper
import Q473VolumeMatchingPowerUpper
open Filter Module Polynomial
namespace Q473Plus.Cad

theorem volume_tagged_ray_upper {I C : Type} {R : I → Type}
    [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    (S : ℕ → Submodule ℂ (∀ i, R i)) [∀ k, FiniteDimensional ℂ (S k)]
    (tag : I → Option C) (marked : Finset C)
    (e d : C → ℕ) (r : ℕ) (q : Polynomial ℝ) (m : ℕ → ℕ)
    (outside : ∀ k (a : S k) i, (¬∃ c : ↥marked, tag i = some c.val) → a.val i = 0)
    (err : ↥marked → ℕ → Polynomial ℝ)
    (branch : ∀ c : ↥marked,
      (∑ j ∈ Finset.range (e c.val), err c j).degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop,
        (finrank ℂ (LinearMap.range (volumeBranchRestriction (S k) tag c.val)) : ℝ) ≤
          (e c.val : ℝ) * d c.val * q.eval (m k : ℝ) +
            (∑ j ∈ Finset.range (e c.val), err c j).eval (m k : ℝ)) :
    ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (S k) : ℝ) ≤
        ((∑ c ∈ marked, e c * d c : ℕ) : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ) := by
  classical
  let f := fun k (c : ↥marked) => volumeBranchRestriction (S k) tag c.val
  have localRank (c : ↥marked) : ∃ E : Polynomial ℝ, E.degree < (r : WithBot ℕ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (LinearMap.range (f k c).rangeRestrict) : ℝ) ≤
        ((e c.val * d c.val : ℕ) : ℝ) * q.eval (m k : ℝ) + E.eval (m k : ℝ) := by
    refine ⟨_, (branch c).1, ?_⟩
    filter_upwards [(branch c).2] with k hk
    have onto : Function.Surjective (f k c).rangeRestrict := by
      rintro ⟨_,a,rfl⟩
      exact ⟨a,rfl⟩
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, Nat.cast_mul]
    exact hk
  obtain ⟨E, hE, hu⟩ := volume_joint_image_upper r q m (fun c : ↥marked => e c.val)
    (fun c => d c.val) (fun k => ↥(S k)) (fun c k => ↥(LinearMap.range (f k c)))
    (fun k c => (f k c).rangeRestrict) localRank
  refine ⟨E, hE, ?_⟩
  filter_upwards [hu] with k hk
  let g := LinearMap.pi fun c : ↥marked => (f k c).rangeRestrict
  have inj : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    funext i
    by_cases hi : ∃ c : ↥marked, tag i = some c.val
    · obtain ⟨c,hc⟩ := hi
      have he : f k c a = f k c b :=
        congrArg (fun z : LinearMap.range (f k c) => z.val) (congrFun h c)
      exact congrFun he ⟨i,hc⟩
    · exact (outside k a i hi).trans (outside k b i hi).symm
  have dim := g.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr inj, finrank_bot, add_zero] at dim
  have mass : (∑ c : ↥marked, e c.val * d c.val) = ∑ c ∈ marked, e c * d c :=
    Finset.sum_attach marked (fun c => e c * d c)
  rw [← dim, ← mass]
  exact hk

#print axioms volume_tagged_ray_upper
end Q473Plus.Cad
