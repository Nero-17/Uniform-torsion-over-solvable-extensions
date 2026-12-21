import TateNative67Trace
namespace Q473Plus.TateQuotient48
variable {G R I : Type} [Group G] [Fintype G] [CommRing R] [Fintype I]
    (ρ : G →* (R ≃+* R)) (a b : I → R)

noncomputable def coeff74 (i : I) : R →ₗ[↥(invariants ρ)] ↥(invariants ρ) where
  toFun x := ⟨∑ g : G, ρ g (b i * x), traceFixed67 ρ (b i * x)⟩
  map_add' x y := by
    apply Subtype.ext
    change (∑ g : G, ρ g (b i * (x + y))) = (∑ g : G, ρ g (b i * x)) + ∑ g : G, ρ g (b i * y)
    simp only [mul_add, map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    apply Subtype.ext
    change (∑ g : G, ρ g (b i * (c.val * x))) = c.val * ∑ g : G, ρ g (b i * x)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [mul_left_comm (b i) c.val x, map_mul, c.property g]

noncomputable def coordinates74 :
    R →ₗ[↥(invariants ρ)] (I → ↥(invariants ρ)) := LinearMap.pi (coeff74 ρ b)

noncomputable def reconstruct74 :
    (I → ↥(invariants ρ)) →ₗ[↥(invariants ρ)] R where
  toFun v := ∑ i : I, a i * (v i).val
  map_add' v w := by
    change (∑ i : I, a i * ((v i).val + (w i).val)) = (∑ i : I, a i * (v i).val) + ∑ i : I, a i * (w i).val
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    change (∑ i : I, a i * (c.val * (v i).val)) = c.val * ∑ i : I, a i * (v i).val
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm _ _ _

theorem retract74
    (one : ∑ i, a i * ρ 1 (b i) = 1)
    (zero : ∀ g : G, g ≠ 1 → ∑ i, a i * ρ g (b i) = 0) :
    (reconstruct74 ρ a).comp (coordinates74 ρ b) = LinearMap.id := by
  classical
  apply LinearMap.ext
  intro x
  change (∑ i, a i * ∑ g : G, ρ g (b i * x)) = x
  simp only [Finset.mul_sum, map_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ g : G, (∑ i, a i * ρ g (b i)) * ρ g x := by
      simp only [Finset.sum_mul, mul_assoc]
    _ = (∑ i, a i * ρ 1 (b i)) * ρ 1 x := by
      apply Finset.sum_eq_single 1
      · intro g _ hg
        rw [zero g hg, zero_mul]
      · simp
    _ = x := by rw [one, one_mul, map_one]; rfl

end Q473Plus.TateQuotient48
