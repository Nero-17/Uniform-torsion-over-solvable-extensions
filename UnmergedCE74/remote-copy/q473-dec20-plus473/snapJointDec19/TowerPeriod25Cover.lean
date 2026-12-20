import TowerFiniteImage

namespace Q473Plus.Cad

variable {U H X Y : Type} [Group U] [Group H]

/-- The lifted endpoint of a loop agrees with its left coset.
Only transitivity on the finite sheet set is needed from density. -/
theorem period25_endpoint (γ : U →* H) (S : Subgroup H)
    (ρ : U →* Equiv.Perm X) (x : X)
    (loops : Function.Surjective (fun u : U => (↑(γ u) : H ⧸ S)))
    (connected : Function.Surjective (fun u : U => ρ u x))
    (stab : ∀ u, ρ u x = x ↔ γ u ∈ S) :
    ∃ e : (H ⧸ S) ≃ X, e (↑(1 : H)) = x ∧
      ∀ u : U, ∀ q : H ⧸ S, e (γ u • q) = ρ u (e q) := by
  classical
  have eq (u v : U) :
      (↑(γ u) : H ⧸ S) = ↑(γ v) ↔ ρ u x = ρ v x := by
    rw [QuotientGroup.eq, ← map_inv, ← map_mul, ← stab]
    rw [map_mul, map_inv]
    change (ρ u).symm (ρ v x) = x ↔ _
    rw [Equiv.symm_apply_eq, eq_comm]
  have reps := loops
  choose r hr using reps
  let f : (H ⧸ S) → X := fun q => ρ (r q) x
  have val (u : U) : f ↑(γ u) = ρ u x :=
    (eq _ u).mp (hr _)
  have inj : Function.Injective f := by
    intro q t h
    exact (hr q).symm.trans (((eq (r q) (r t)).mpr h).trans (hr t))
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨u, rfl⟩ := connected y
    exact ⟨_, val u⟩
  refine ⟨Equiv.ofBijective f ⟨inj, sur⟩, ?_, ?_⟩
  · change f ↑(1 : H) = x
    simpa using val 1
  · intro u q
    obtain ⟨v, rfl⟩ := loops q
    change f ↑(γ u * γ v) = ρ u (f ↑(γ v))
    rw [← map_mul, val, val, map_mul]
    rfl

def period25_reduce {S T : Subgroup H} (h : S ≤ T) : (H ⧸ S) → (H ⧸ T) :=
  Quotient.lift (fun a : H => (↑a : H ⧸ T)) (by
    intro a b hab
    exact QuotientGroup.eq.mpr (h (QuotientGroup.eq.mp
      (show (↑a : H ⧸ S) = ↑b from Quotient.sound hab))))

/-- Pointed equivariance forces the transition to be coset reduction. -/
theorem period25_reduction (γ : U →* H) {S T : Subgroup H} (h : S ≤ T)
    (loops : Function.Surjective (fun u : U => (↑(γ u) : H ⧸ S)))
    (ρ : U →* Equiv.Perm X) (τ : U →* Equiv.Perm Y)
    (e : (H ⧸ S) ≃ X) (d : (H ⧸ T) ≃ Y)
    (he : ∀ u : U, ∀ q : H ⧸ S, e (γ u • q) = ρ u (e q))
    (hd : ∀ u : U, ∀ q : H ⧸ T, d (γ u • q) = τ u (d q))
    (p : X → Y) (base : p (e ↑(1 : H)) = d ↑(1 : H))
    (hp : ∀ u x, p (ρ u x) = τ u (p x)) :
    ∀ q : H ⧸ S, p (e q) = d (period25_reduce h q) := by
  intro q
  obtain ⟨u, rfl⟩ := loops q
  change p (e ↑(γ u)) = d ↑(γ u)
  have a := he u ↑(1 : H)
  have b := hd u ↑(1 : H)
  change e ↑(γ u * 1) = _ at a
  change d ↑(γ u * 1) = _ at b
  rw [mul_one] at a b
  rw [a, hp, base, b]

end Q473Plus.Cad
