import TateNative58Free
namespace Q473Plus.TateQuotient48
variable {G R I : Type} [Group G] [Fintype G] [CommRing R] [Fintype I]
    (ρ : G →* (R ≃+* R)) (a b : I → R)

theorem traceFixed67 (x : R) (s : G) :
    ρ s (∑ g : G, ρ g x) = ∑ g : G, ρ g x := by
  rw [map_sum]
  calc
    (∑ g : G, ρ s (ρ g x)) = ∑ g : G, ρ (s * g) x := by
      apply Finset.sum_congr rfl
      intro g _
      rw [map_mul]
      rfl
    _ = ∑ g : G, ρ g x := Equiv.sum_comp (Equiv.mulLeft s) (fun g => ρ g x)

theorem traceDual67
    (one : ∑ i, a i * ρ 1 (b i) = 1)
    (zero : ∀ g : G, g ≠ 1 → ∑ i, a i * ρ g (b i) = 0)
    (x : R) :
    ∃ c : I → ↥(invariants ρ), ∑ i, a i * (c i).val = x := by
  classical
  refine ⟨fun i => ⟨∑ g : G, ρ g (b i * x), traceFixed67 ρ (b i * x)⟩, ?_⟩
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
