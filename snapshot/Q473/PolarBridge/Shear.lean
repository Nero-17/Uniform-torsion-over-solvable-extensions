import Q473.Polar.Fourfold
import Q473.Polar.Inverse

namespace Q473.PolarBridge

open Q473.Polar

noncomputable section

def pairEquiv (A : Type*) [NormedRing A] [Algebra ℚ A] :
    ((A × A) × (A × A)) ≃ₗ[ℚ] (Fin 4 → A) where
  toFun x := ![x.1.1, x.1.2, x.2.1, x.2.2]
  invFun v := ((v 0, v 1), (v 2, v 3))
  left_inv x := rfl
  right_inv v := by funext k; fin_cases k <;> rfl
  map_add' x y := by funext k; fin_cases k <;> rfl
  map_smul' r x := by funext k; fin_cases k <;> rfl

variable {A : Type*} [NormedRing A] [Algebra ℚ A] {P : ℕ}

@[simp] theorem pairEquiv_zero (x : (A × A) × (A × A)) :
    pairEquiv A x 0 = x.1.1 := rfl

@[simp] theorem pairEquiv_one (x : (A × A) × (A × A)) :
    pairEquiv A x 1 = x.1.2 := rfl

@[simp] theorem pairEquiv_two (x : (A × A) × (A × A)) :
    pairEquiv A x 2 = x.2.1 := rfl

@[simp] theorem pairEquiv_three (x : (A × A) × (A × A)) :
    pairEquiv A x 3 = x.2.2 := rfl

theorem pairEquiv_symm_apply (v : Fin 4 → A) :
    (pairEquiv A).symm v = ((v 0, v 1), (v 2, v 3)) := rfl

theorem pairEquiv_mem_fourthLattice (L : AddSubgroup A) (x : (A × A) × (A × A)) :
    pairEquiv A x ∈ fourthLattice L ↔ x ∈ (L.prod L).prod (L.prod L) := by
  change (∀ k, pairEquiv A x k ∈ L) ↔
    (x.1.1 ∈ L ∧ x.1.2 ∈ L) ∧ (x.2.1 ∈ L ∧ x.2.2 ∈ L)
  constructor
  · exact fun h => ⟨⟨h 0, h 1⟩, h 2, h 3⟩
  · rintro ⟨⟨h₀, h₁⟩, h₂, h₃⟩ k
    fin_cases k
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃

theorem pairEquiv_mem_fourthShort (L : AddSubgroup A) (r : ℝ)
    (x : (A × A) × (A × A)) :
    pairEquiv A x ∈ fourthShort L r ↔
      x ∈ ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup.prod
        ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup := by
  rw [fourthShort, Submodule.mem_pi]
  simp only [Set.mem_univ, forall_true_left]
  exact pairEquiv_mem_fourthLattice (shortSpan L r).toAddSubgroup x

def fourT (Z : (A × A) →+ (A × A)) (s : PolarPrime P) :
    (Fin 4 → A) ≃ₗ[ℚ] (Fin 4 → A) :=
  ((pairEquiv A).symm.trans (polarT s.prime.ne_zero s.a s.c Z)).trans (pairEquiv A)

theorem fourT_apply (Z : (A × A) →+ (A × A)) (s : PolarPrime P) (v : Fin 4 → A) :
    fourT Z s v = pairEquiv A (polarT s.prime.ne_zero s.a s.c Z ((pairEquiv A).symm v)) :=
  rfl

theorem fourT_pairEquiv (Z : (A × A) →+ (A × A)) (s : PolarPrime P)
    (x : (A × A) × (A × A)) :
    fourT Z s (pairEquiv A x) = pairEquiv A (polarT s.prime.ne_zero s.a s.c Z x) := by
  rw [fourT_apply, LinearEquiv.symm_apply_apply]

theorem fourT_symm_pairEquiv (Z : (A × A) →+ (A × A)) (s : PolarPrime P)
    (x : (A × A) × (A × A)) :
    (fourT Z s).symm (pairEquiv A x) =
      pairEquiv A ((polarT s.prime.ne_zero s.a s.c Z).symm x) := by
  apply (fourT Z s).injective
  rw [LinearEquiv.apply_symm_apply, fourT_pairEquiv, LinearEquiv.apply_symm_apply]

theorem fourT_clear (L : AddSubgroup A) (Z : (A × A) →+ (A × A))
    (hZ : ∀ x ∈ L.prod L, Z x ∈ L.prod L) (s : PolarPrime P) :
    ∀ x ∈ fourthLattice L, s.p • fourT Z s x ∈ fourthLattice L ∧
      s.p • (fourT Z s).symm x ∈ fourthLattice L := by
  intro x hx
  obtain ⟨u, rfl⟩ := (pairEquiv A).surjective x
  simp only [fourT_pairEquiv, fourT_symm_pairEquiv, ← map_nsmul (pairEquiv A),
    pairEquiv_mem_fourthLattice]
  exact polarT_denominators s.prime.ne_zero s.a s.c Z (L.prod L) hZ
    ((pairEquiv_mem_fourthLattice L u).mp hx)

end

end Q473.PolarBridge
