import Legendre473ProperProjective

open MvPolynomial HomogeneousLocalization

namespace Q473Plus.Effect.RankTables
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "G" => MvPolynomial.homogeneousSubmodule (Fin 2) ℚ
local notation "σ" => Equiv.swap (0 : Fin 2) 1

def legendre473_swap_graded : G →+*ᵍ G where
  toRingHom := (MvPolynomial.rename (R := ℚ) σ).toRingHom
  map_mem := by
    intro i p hp
    exact IsHomogeneous.rename_isHomogeneous (f := σ) (φ := p) (n := i) hp

private lemma swap_powers {i j : Fin 2} (h : σ i = j) :
    Submonoid.powers (X i : MvPolynomial (Fin 2) ℚ) ≤
      (Submonoid.powers (X j)).comap legendre473_swap_graded := by
  rintro _ ⟨n, rfl⟩
  refine ⟨n, ?_⟩
  change X j ^ n = MvPolynomial.rename (R := ℚ) σ (X i ^ n)
  rw [map_pow, rename_X, h]

private lemma swap_twice (p : MvPolynomial (Fin 2) ℚ) :
    legendre473_swap_graded (legendre473_swap_graded p) = p := by
  change MvPolynomial.rename σ (MvPolynomial.rename σ p) = p
  rw [rename_rename, show (σ : Fin 2 → Fin 2) ∘ σ = id from
    funext fun i => Equiv.swap_apply_self _ _ _, rename_id_apply]

private lemma swap_left_inv {i j : Fin 2} (h : σ i = j) (k : σ j = i)
    (x : Away G (X i)) :
    HomogeneousLocalization.map legendre473_swap_graded (swap_powers k)
      (HomogeneousLocalization.map legendre473_swap_graded (swap_powers h) x) = x := by
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective
    (𝒜 := G) (x := Submonoid.powers (X i : MvPolynomial (Fin 2) ℚ)) x
  rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  exact NumDenSameDeg.ext _ rfl (swap_twice _) (swap_twice _)

def legendre473_swap_equiv : Away G (X 0) ≃+* Away G (X 1) where
  toFun := HomogeneousLocalization.map legendre473_swap_graded
    (swap_powers (Equiv.swap_apply_left _ _))
  invFun := HomogeneousLocalization.map legendre473_swap_graded
    (swap_powers (Equiv.swap_apply_right _ _))
  left_inv := swap_left_inv (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _)
  right_inv := swap_left_inv (Equiv.swap_apply_right _ _) (Equiv.swap_apply_left _ _)
  map_mul' := map_mul (HomogeneousLocalization.map legendre473_swap_graded
    (swap_powers (Equiv.swap_apply_left _ _)))
  map_add' := map_add (HomogeneousLocalization.map legendre473_swap_graded
    (swap_powers (Equiv.swap_apply_left _ _)))

theorem legendre473_swap_equiv_mk (n : ℕ) (p : MvPolynomial (Fin 2) ℚ)
    (hp : p ∈ G (n • (1 : ℕ))) :
    legendre473_swap_equiv
      (Away.mk G (show X 0 ∈ G 1 from isHomogeneous_X _ _) n p hp) =
    Away.mk G (show X 1 ∈ G 1 from isHomogeneous_X _ _) n (MvPolynomial.rename σ p)
      (IsHomogeneous.rename_isHomogeneous (f := σ) (φ := p) (n := n • (1 : ℕ)) hp) := by
  change HomogeneousLocalization.map legendre473_swap_graded
    (swap_powers (Equiv.swap_apply_left (0 : Fin 2) 1))
    (Away.mk G (show X 0 ∈ G 1 from isHomogeneous_X _ _) n p hp) = _
  unfold Away.mk
  rw [HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  refine NumDenSameDeg.ext _ rfl rfl ?_
  change MvPolynomial.rename (R := ℚ) σ (X 0 ^ n) = X 1 ^ n
  rw [map_pow, rename_X, Equiv.swap_apply_left]

theorem legendre473_swap_ratio :
    legendre473_swap_equiv
      (Away.mk G (show X 0 ∈ G 1 from isHomogeneous_X _ _) 1 (X 1)
        (by rw [one_smul]; exact isHomogeneous_X _ _)) =
    Away.mk G (show X 1 ∈ G 1 from isHomogeneous_X _ _) 1 (X 0)
      (by rw [one_smul]; exact isHomogeneous_X _ _) := by
  rw [legendre473_swap_equiv_mk]
  unfold Away.mk
  apply congrArg HomogeneousLocalization.mk
  refine NumDenSameDeg.ext _ rfl ?_ rfl
  change MvPolynomial.rename (R := ℚ) σ (X 1) = X 0
  rw [rename_X, Equiv.swap_apply_right]

end
end Q473Plus.Effect.RankTables
