import RankSand
import Coker
import Quot
namespace Q473Plus.Lie.Nearby
open Matrix


theorem quotient_kernel_image04 {R X Y : Type} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (q : R) (π α : X →ₗ[R] Y) (t : Y →ₗ[R] X)
    (inj : Function.Injective fun x : X => q • x)
    (left : ∀ x, t (π x) = q • x) (right : ∀ y, π (t y) = q • y)
    (ℓ e b : ℕ) (order : Nat.card (Y ⧸ α.range) = ℓ ^ e) (le : e ≤ b) :
    let K := LinearMap.ker (((q • (LinearMap.id : Y →ₗ[R] Y)).range).mkQ.comp π)
    Set.range t = (K : Set X) ∧
    (∀ x, t (α x) ∈ K) ∧ (∀ v ∈ K, ∃ x, t (α x) = (ℓ : R)^b • v) := by
  intro K
  have ker : ∀ x, x ∈ K ↔ ∃ y, π x = q • y := by
    intro x
    change ((q • (LinearMap.id : Y →ₗ[R] Y)).range).mkQ (π x) = 0 ↔ _
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    constructor
    · rintro ⟨y, eq⟩
      exact ⟨y, eq.symm⟩
    · rintro ⟨y, eq⟩
      exact ⟨y, eq.symm⟩
  have image := quotient_lattice_exact_range q π t (K : Set X) inj ker left right
  refine ⟨image, fun x => (ker _).mpr ⟨α x, right _⟩, ?_⟩
  intro v hv
  have mem : v ∈ Set.range t := by rw [image]; exact hv
  obtain ⟨y, hy⟩ := mem
  obtain ⟨x, hx⟩ := coker_degree_lift α ℓ e b order le y
  exact ⟨x, by rw [hx, map_smul, hy]⟩

theorem rank_sand_marked04 {R V : Type} [CommRing R] [CommRing V]
    [IsDomain V] [ValuationRing V] {r d : ℕ} [NeZero r]
    (total : ∀ x y : V, x ∣ y ∨ y ∣ x)
    (j : R →+* V) (β : Fin r → V) (p δ : V)
    (hp : p ≠ 0) (hnu : ¬ IsUnit p) (a b n : ℕ) (hn : a + b < n)
    (hδ : δ^2 ∣ p^a) (w : Fin d → V) (i : Fin d) (hi : IsUnit (w i))
    (f : Fin r → Fin r → Matrix (Fin d) (Fin d) R)
    {Y : Type} [AddCommGroup Y] [Module R Y]
    (ℓ e : ℕ) (q : R)
    (π α : (Fin r → Fin d → R) →ₗ[R] Y)
    (t : Y →ₗ[R] (Fin r → Fin d → R))
    (inj : Function.Injective fun x : Fin r → Fin d → R => q • x)
    (marked : ∀ x, x ∈ LinearMap.ker (((q • (LinearMap.id : Y →ₗ[R] Y)).range).mkQ.comp π) ↔ along j β (p^n) w x)
    (left : ∀ x, t (π x) = q • x) (right : ∀ y, π (t y) = q • y)
    (order : Nat.card (Y ⧸ α.range) = ℓ ^ e) (le : e ≤ b)
    (comp : ∀ x, act f x = t (α x))
    (v : Fin r → Fin d → R) (zero : ((q • (LinearMap.id : Y →ₗ[R] Y)).range).mkQ (π v) = 0)
    (prime : j (ℓ : R) = p) (coord : flat j β v i = w i)
    (P Q : Matrix (Fin d) (Fin d) V) (inv : Q * P = δ • (1 : Matrix (Fin d) (Fin d) V))
    (rep : ∀ l, Repeated (P * columnBlock j β f l * Q)) : False := by
  have lift : flat j β ((ℓ : R)^b • v) i = p^b * w i := by
    rw [← coord]
    unfold flat
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, prime]
    <;> ring
  obtain ⟨_, upper, lower⟩ := quotient_kernel_image04 q π α t inj left right ℓ e b order le
  refine rank_sand_actual total j β p δ hp hnu a b n hn hδ w i hi f ?_ ?_ P Q inv rep
  · intro x
    rw [comp]
    exact (marked _).mp (upper x)
  · obtain ⟨x, hx⟩ := lower v zero
    refine ⟨x, ?_⟩
    rw [comp, hx, lift, sub_self]
    exact dvd_zero _

#print axioms quotient_kernel_image04
#print axioms rank_sand_marked04
end Q473Plus.Lie.Nearby

