import Mathlib

namespace Audit.K02

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem recover (I U : Submodule R M) (h : I ≤ U) :
    (U.map I.mkQ).comap I.mkQ = U := by
  rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr h]

theorem same_phase (I : Submodule R M) (U : ℕ → Submodule R M)
    (start period : ℕ) (inner : ∀ n ≥ start, I ≤ U n)
    (stable : ∀ n ≥ start, (U (n + period)).map I.mkQ = (U n).map I.mkQ) :
    ∀ n ≥ start, U (n + period) = U n := by
  intro n hn
  calc
    U (n + period) = ((U (n + period)).map I.mkQ).comap I.mkQ :=
      (recover I _ (inner _ (by omega))).symm
    _ = ((U n).map I.mkQ).comap I.mkQ := by rw [stable n hn]
    _ = U n := recover I _ (inner n hn)

theorem periodic_of_generators {ι : Type*} [Fintype ι]
    (I : Submodule R M) (U : ℕ → Submodule R M) (v : ℕ → ι → M)
    (start period : ℕ) (inner : ∀ n ≥ start, I ≤ U n)
    (gen : ∀ n ≥ start, U n = Submodule.span R (Set.range (v n)))
    (stable : ∀ i, ∃ b : ℕ, ∀ n ≥ b, v (n + period) i - v n i ∈ I) :
    ∃ b : ℕ, ∀ n ≥ b, U (n + period) = U n := by
  classical
  choose bound hbound using stable
  refine ⟨max start (Finset.univ.sup bound), ?_⟩
  refine same_phase I U (max start (Finset.univ.sup bound)) period
    (fun n hn => inner n (by omega)) ?_
  intro n hn
  have he : I.mkQ ∘ v (n + period) = I.mkQ ∘ v n := by
    funext i
    have hi : bound i ≤ Finset.univ.sup bound :=
      Finset.le_sup (f := bound) (Finset.mem_univ i)
    change I.mkQ (v (n + period) i) = I.mkQ (v n i)
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    exact hbound i n (by omega)
  rw [gen (n + period) (by omega), gen n (by omega),
    Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp, he]

end Audit.K02
