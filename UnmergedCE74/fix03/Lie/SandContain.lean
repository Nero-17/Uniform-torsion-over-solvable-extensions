import RankSand
import Coker
import Quot
namespace Q473Plus.Lie.Nearby
open Matrix


theorem rank_sand_of_quotient_actual {R V : Type} [CommRing R] [CommRing V]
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
    (lattice : Submodule R (Fin r → Fin d → R)) {Z : Type} [AddCommGroup Z] [Module R Z]
    (red : Y →ₗ[R] Z) (redKer : LinearMap.ker red = LinearMap.range (q • (LinearMap.id : Y →ₗ[R] Y)))
    (lineKer : LinearMap.ker (red.comp π) = lattice)
    (marked : ∀ x, x ∈ lattice ↔ along j β (p^n) w x)
    (left : ∀ x, t (π x) = q • x) (right : ∀ y, π (t y) = q • y)
    (order : Nat.card (Y ⧸ α.range) = ℓ ^ e) (le : e ≤ b)
    (comp : ∀ x, act f x = t (α x))
    (v : Fin r → Fin d → R) (zero : red (π v) = 0)
    (prime : j (ℓ : R) = p) (coord : flat j β v i = w i)
    (P Q : Matrix (Fin d) (Fin d) V) (inv : Q * P = δ • (1 : Matrix (Fin d) (Fin d) V))
    (rep : ∀ l, Repeated (P * columnBlock j β f l * Q)) : False := by
  have ker : ∀ x, along j β (p^n) w x ↔ ∃ y, π x = q • y := by
    intro x
    rw [← marked, ← lineKer, LinearMap.mem_ker, LinearMap.comp_apply,
      ← LinearMap.mem_ker, redKer]
    constructor
    · rintro ⟨y, eq⟩
      exact ⟨y, eq.symm⟩
    · rintro ⟨y, eq⟩
      exact ⟨y, eq.symm⟩
  have hv : along j β (p^n) w v := by
    rw [← marked, ← lineKer, LinearMap.mem_ker, LinearMap.comp_apply]
    exact zero
  have lift : flat j β ((ℓ : R)^b • v) i = p^b * w i := by
    rw [← coord]
    unfold flat
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, prime]
    <;> ring
  have image := quotient_lattice_exact_range q π t
    {x | along j β (p^n) w x} inj ker left right
  refine rank_sand_actual total j β p δ hp hnu a b n hn hδ w i hi f ?_ ?_ P Q inv rep
  · intro x
    exact (ker _).mpr ⟨α x, by rw [comp, right]⟩
  · have mem : v ∈ Set.range t := by rw [image]; exact hv
    obtain ⟨y, hy⟩ := mem
    obtain ⟨x, hx⟩ := coker_degree_lift α ℓ e b order le y
    refine ⟨x, ?_⟩
    rw [comp, hx, map_smul, hy, lift, sub_self]
    exact dvd_zero _

#print axioms rank_sand_of_quotient_actual
end Q473Plus.Lie.Nearby



