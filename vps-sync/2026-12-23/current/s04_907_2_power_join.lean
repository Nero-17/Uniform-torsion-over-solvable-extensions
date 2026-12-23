import Mathlib

open NumberField Module

namespace Q473.CE74.R907

universe u

theorem power_join
    (power_span : ∀ {K : Type u} [Field K] [NumberField K]
    (p : PowerBasis ℚ K) (hp : IsIntegral ℤ p.gen),
    let a : 𝓞 K := ⟨p.gen, hp⟩
    let N := Submodule.span ℤ (Set.range (fun i : Fin p.dim => a ^ (i : ℕ)))
    ∃ c : Basis (Fin p.dim) ℤ N, ∃ _b : Basis (Fin p.dim) ℤ (𝓞 K),
      (∀ i, (c i : 𝓞 K) = a ^ (i : ℕ)) ∧ Finite ((𝓞 K) ⧸ N))
    (trace_cast : ∀ {K : Type u} [Field K] [NumberField K]
    (p : PowerBasis ℚ K) (hp : IsIntegral ℤ p.gen),
    let a : 𝓞 K := ⟨p.gen, hp⟩
    algebraMap ℤ ℚ (Algebra.discr ℤ (fun i : Fin p.dim => a ^ (i : ℕ))) =
      (Algebra.traceMatrix ℚ p.basis).det)
    (power_discr : ∀ (K : Type u) [Field K] [NumberField K]
    {n : ℕ} (b : Basis (Fin n) ℤ (𝓞 K)) (a : 𝓞 K)
    (N : Submodule ℤ (𝓞 K)) (c : Basis (Fin n) ℤ N)
    [Finite ((𝓞 K) ⧸ N)] (hc : ∀ i, (c i : 𝓞 K) = a ^ i.val)
    (D : ℤ) (hD : D = Algebra.discr ℤ (fun i : Fin n => a ^ i.val)),
    D = (Nat.card ((𝓞 K) ⧸ N) : ℤ) ^ 2 * NumberField.discr K ∧
    D ≠ 0 ∧ |NumberField.discr K| ≤ |D|)
    (K : Type u) [Field K] [NumberField K] (p : PowerBasis ℚ K) (d : ℤ) (D : ℕ)
    (hp : IsIntegral ℤ p.gen)
    (hd : algebraMap ℤ ℚ d = (Algebra.traceMatrix ℚ p.basis).det)
    (hd0 : d ≠ 0) (hD : D = d.natAbs) (hpos : 0 < D) :
    let a : 𝓞 K := ⟨p.gen, hp⟩
    let N := Submodule.span ℤ (Set.range (fun i : Fin p.dim => a ^ (i : ℕ)))
    d = (Nat.card ((𝓞 K) ⧸ N) : ℤ)^2 * NumberField.discr K ∧
    0 < (NumberField.discr K).natAbs ∧ (NumberField.discr K).natAbs ≤ D ∧
    D = d.natAbs := by
  intro a N
  have he : d = Algebra.discr ℤ (fun i : Fin p.dim => a ^ i.val) := by
    have hh := hd.trans (trace_cast p hp).symm
    change (d : ℚ) = ((Algebra.discr ℤ (fun i : Fin p.dim => a ^ i.val) : ℤ) : ℚ) at hh
    exact_mod_cast hh
  obtain ⟨c, b, hc, hfin⟩ := power_span p hp
  letI : Finite ((𝓞 K) ⧸ N) := hfin
  obtain ⟨eq, _, hle⟩ := power_discr K b a N c hc d he
  refine ⟨eq, Int.natAbs_pos.mpr (NumberField.discr_ne_zero K), ?_, hD⟩
  rw [hD]
  exact_mod_cast (show ((NumberField.discr K).natAbs : ℤ) ≤ (d.natAbs : ℤ) by
    simpa only [Int.natCast_natAbs] using hle)

end Q473.CE74.R907
