import TateNative67Trace
import TateNative67Free
namespace Q473Plus.TateQuotient48
open Q473Plus.Regular80F7
variable {G R : Type} [Group G] [CommRing R] (ρ : G →* (R ≃+* R))

theorem deltaExpand74
    (sep : ∀ g : G, g ≠ 1 → ∃ b : R, IsUnit (ρ g b - b))
    (S : Finset G) (hS : 1 ∉ S) :
    ∃ (ι : Type) (fi : Fintype ι), letI := fi; ∃ a b : ι → R, (∑ i, a i * ρ 1 (b i)) = 1 ∧
                                    ∀ s ∈ S, (∑ i, a i * ρ s (b i)) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, ?_, ?_⟩ <;> simp
  | @insert g S hg ih =>
    have hne : g ≠ 1 := fun h => hS (Finset.mem_insert.mpr (Or.inl h.symm))
    have hs : 1 ∉ S := fun h => hS (Finset.mem_insert.mpr (Or.inr h))
    obtain ⟨ι, fi, a, b, one, zero⟩ := ih hs
    letI : Fintype ι := fi
    obtain ⟨z, u, hu⟩ := sep g hne
    let c : R := ↑(u⁻¹)
    have hc : c * (ρ g z - z) = 1 := by rw [← hu]; exact u.inv_mul
    let a' : ι ⊕ ι → R := Sum.elim (fun i => c * ρ g z * a i) (fun i => -c * a i)
    let b' : ι ⊕ ι → R := Sum.elim b (fun i => z * b i)
    have expand (s : G) : (∑ i, a' i * ρ s (b' i)) =
        c * (ρ g z - ρ s z) * (∑ i, a i * ρ s (b i)) := by
      rw [Fintype.sum_sum_type, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change c * ρ g z * a i * ρ s (b i) + -c * a i * ρ s (z * b i) = _
      rw [map_mul]
      ring
    refine ⟨ι ⊕ ι, inferInstance, a', b', ?_, ?_⟩
    · rw [expand, one, mul_one, map_one]
      exact hc
    · intro s h
      rw [expand]
      rcases Finset.mem_insert.mp h with rfl | h
      · rw [sub_self, mul_zero, zero_mul]
      · rw [zero s h, mul_zero]

theorem finiteChart74 [Fintype G] {k : Type} [Field k] (j : MvPolynomial G k →+* R)
    (action : ∀ g i, ρ g (j (MvPolynomial.X i)) = j (MvPolynomial.X (i * g⁻¹)))
    (c : {g : G // g ≠ 1} → G)
    (unit : ∀ g, IsUnit (j (difference84 k G g.val (c g)))) :
    Module.Finite ↥(invariants ρ) R := by
  classical
  have sep : ∀ g : G, g ≠ 1 → ∃ b : R, IsUnit (ρ g b - b) := by
    intro g hg
    refine ⟨j (MvPolynomial.X (c ⟨g,hg⟩)), ?_⟩
    rw [action, ← map_sub]
    exact unit ⟨g,hg⟩
  obtain ⟨ι, fi, a, b, one, zero⟩ :=
    deltaExpand74 ρ sep (Finset.univ.erase 1) (by simp)
  letI : Fintype ι := fi
  refine ⟨⟨Finset.univ.image a, ?_⟩⟩
  apply top_unique
  intro x _
  obtain ⟨v, hv⟩ := traceDual67 ρ a b one
    (fun g hg => zero g (Finset.mem_erase.mpr ⟨hg, Finset.mem_univ _⟩)) x
  rw [← hv]
  apply Submodule.sum_mem
  intro i _
  rw [mul_comm]
  change v i • a i ∈ Submodule.span ↥(invariants ρ) (↑(Finset.univ.image a) : Set R)
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

end Q473Plus.TateQuotient48
