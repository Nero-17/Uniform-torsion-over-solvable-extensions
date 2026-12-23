import Mathlib

namespace Q473.CE74.Hilbert2574
open Polynomial Module

/-- A polynomial is determined by the integral tail, including threshold zero. -/
theorem tail_unique (P Q : Polynomial ℚ) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → P.eval (n : ℚ) = Q.eval (n : ℚ)) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  let j : ℕ → ℚ := fun n => ((N + n : ℕ) : ℚ)
  have hj : Function.Injective j := by
    intro m n he
    change ((N + m : ℕ) : ℚ) = ((N + n : ℕ) : ℚ) at he
    exact Nat.add_left_cancel (Nat.cast_injective he)
  apply (Set.infinite_range_of_injective hj).mono
  rintro _ ⟨n,rfl⟩
  exact h (N+n) (Nat.le_add_right _ _)

variable {k : Type*} [Field k]

/-- The connecting homomorphism vanishes when its target does. -/
theorem exact_section_dim {L M R D : Type*}
    [AddCommGroup L] [Module k L] [AddCommGroup M] [Module k M]
    [AddCommGroup R] [Module k R] [AddCommGroup D] [Module k D]
    [FiniteDimensional k M]
    (i : L →ₗ[k] M) (q : M →ₗ[k] R) (δ : R →ₗ[k] D)
    (hi : Function.Injective i) (hm : LinearMap.range i = LinearMap.ker q)
    (hr : LinearMap.range q = LinearMap.ker δ) (hd : Subsingleton D) :
    finrank k M = finrank k L + finrank k R := by
  have sur : LinearMap.range q = ⊤ := by
    rw [hr]
    exact top_unique (fun x _ => LinearMap.mem_ker.mpr (hd.elim _ _))
  have e := q.finrank_range_add_finrank_ker
  rw [sur, finrank_top, ← hm, LinearMap.finrank_range_of_inj hi] at e
  exact e.symm.trans (Nat.add_comm _ _)

variable {Pol Sh : Type*}
  (V : Pol → Sh → ℕ → Type*) [∀ A G n, AddCommGroup (V A G n)]
  [∀ A G n, Module k (V A G n)] [∀ A G n, FiniteDimensional k (V A G n)]
  (HP : Pol → Sh → Polynomial ℚ)

/-- The section characterization, always at the *same* polarization. -/
def Tail (k : Type*) [Field k] (V : Pol → Sh → ℕ → Type*)
    [∀ A G n, AddCommGroup (V A G n)] [∀ A G n, Module k (V A G n)]
    (HP : Pol → Sh → Polynomial ℚ) (A : Pol) (G : Sh) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → (HP A G).eval (n : ℚ) = (finrank k (V A G n) : ℚ)

/-- Additivity from the beginning of the cohomology sequence of the twists.
The bound records all three Hilbert thresholds and the obstruction threshold. -/
theorem hilbert_add (A : Pol) (L M R : Sh)
    (D : ℕ → Type*) [∀ n, AddCommGroup (D n)] [∀ n, Module k (D n)]
    (i : ∀ n, V A L n →ₗ[k] V A M n)
    (q : ∀ n, V A M n →ₗ[k] V A R n) (δ : ∀ n, V A R n →ₗ[k] D n)
    (hi : ∀ n, Function.Injective (i n))
    (hm : ∀ n, LinearMap.range (i n) = LinearMap.ker (q n))
    (hr : ∀ n, LinearMap.range (q n) = LinearMap.ker (δ n))
    (l m r d : ℕ) (hl : Tail k V HP A L l) (hu : Tail k V HP A M m)
    (hv : Tail k V HP A R r) (hd : ∀ n, d ≤ n → Subsingleton (D n)) :
    HP A M = HP A L + HP A R ∧
    ∀ n, max (max l m) (max r d) ≤ n →
      finrank k (V A M n) = finrank k (V A L n) + finrank k (V A R n) := by
  have dim : ∀ n, max (max l m) (max r d) ≤ n →
      finrank k (V A M n) = finrank k (V A L n) + finrank k (V A R n) := by
    intro n hn
    exact exact_section_dim (i n) (q n) (δ n) (hi n) (hm n) (hr n)
      (hd n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
  refine ⟨tail_unique _ _ (max (max l m) (max r d)) ?_,dim⟩
  intro n hn
  have h := max_le_iff.mp hn
  rw [Polynomial.eval_add, hu n (max_le_iff.mp h.1).2, hl n (max_le_iff.mp h.1).1,
    hv n (max_le_iff.mp h.2).1, dim n hn, Nat.cast_add]

/-- The section equivalence of a finite direct sum is used without choosing
any nonzero basis vector. Thus the empty free sheaf is included. -/
theorem hilbert_free (A : Pol) (O G : Sh) (t : ℕ)
    (split : ∀ n, V A G n ≃ₗ[k] (Fin t → V A O n))
    (l m : ℕ) (hl : Tail k V HP A O l) (hm : Tail k V HP A G m) :
    HP A G = t • HP A O ∧
    ∀ n, max l m ≤ n → finrank k (V A G n) = t * finrank k (V A O n) := by
  have dim : ∀ n, finrank k (V A G n) = t * finrank k (V A O n) := by
    intro n
    rw [(split n).finrank_eq, Module.finrank_pi_fintype]
    simp
  refine ⟨tail_unique _ _ (max l m) ?_, fun n _ => dim n⟩
  intro n hn
  have hs : (t • HP A O).eval (n : ℚ) = (t : ℚ) * (HP A O).eval (n : ℚ) := by
    have aux : ∀ u : ℕ, (u • HP A O).eval (n : ℚ) = (u : ℚ) * (HP A O).eval (n : ℚ) := by
      intro u
      induction u with
      | zero => simp
      | succ u ih => rw [succ_nsmul, Polynomial.eval_add, ih, Nat.cast_succ, add_mul, one_mul]
    exact aux t
  rw [hs, hm n (max_le_iff.mp hn).2, hl n (max_le_iff.mp hn).1, dim n, Nat.cast_mul]

end Q473.CE74.Hilbert2574

namespace Q473.CE74.Hilbert2574
open AlgebraicGeometry CategoryTheory Filter Polynomial Module
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4500
variable {K : Type} [Field K] {E : Scheme.{0}}
    (T : ℕ → E.Modules ⥤ E.Modules)

/-- The actual section maps are fixed by the two arrows of S. The cohomology
sequence and high-twist vanishing remain separate geometric inputs. -/
theorem twisted_add (S : ShortComplex E.Modules) (hS : S.ShortExact)
    [∀ n, Module K Γ((T n).obj S.X₁, ⊤)]
    [∀ n, Module K Γ((T n).obj S.X₂, ⊤)]
    [∀ n, Module K Γ((T n).obj S.X₃, ⊤)]
    [∀ n, FiniteDimensional K Γ((T n).obj S.X₂, ⊤)]
    (D : ℕ → Type) [∀ n, AddCommGroup (D n)] [∀ n, Module K (D n)]
    (les : S.ShortExact → ∀ n,
      ∃ (i : Γ((T n).obj S.X₁, ⊤) →ₗ[K] Γ((T n).obj S.X₂, ⊤))
        (q : Γ((T n).obj S.X₂, ⊤) →ₗ[K] Γ((T n).obj S.X₃, ⊤))
        (δ : Γ((T n).obj S.X₃, ⊤) →ₗ[K] D n),
        (∀ x, i x = ((T n).map S.f).app ⊤ x) ∧
        (∀ x, q x = ((T n).map S.g).app ⊤ x) ∧
        Function.Injective i ∧ LinearMap.range i = LinearMap.ker q ∧
          LinearMap.range q = LinearMap.ker δ)
    (van : ∀ᶠ n in atTop, Subsingleton (D n))
    (P Q R : Polynomial ℚ)
    (hl : ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) = (finrank K Γ((T n).obj S.X₁, ⊤) : ℚ))
    (hm : ∀ᶠ n : ℕ in atTop, Q.eval (n : ℚ) = (finrank K Γ((T n).obj S.X₂, ⊤) : ℚ))
    (hr : ∀ᶠ n : ℕ in atTop, R.eval (n : ℚ) = (finrank K Γ((T n).obj S.X₃, ⊤) : ℚ)) :
    Q = P + R ∧ ∃ N : ℕ, ∀ n ≥ N,
      finrank K Γ((T n).obj S.X₂, ⊤) =
        finrank K Γ((T n).obj S.X₁, ⊤) + finrank K Γ((T n).obj S.X₃, ⊤) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.and (hm.and (hr.and van)))
  have dim : ∀ n ≥ N, finrank K Γ((T n).obj S.X₂, ⊤) =
      finrank K Γ((T n).obj S.X₁, ⊤) + finrank K Γ((T n).obj S.X₃, ⊤) := by
    intro n hn
    obtain ⟨i,q,δ,_,_,hi,he,hq⟩ := les hS n
    exact exact_section_dim i q δ hi he hq (hN n hn).2.2.2
  refine ⟨tail_unique _ _ N ?_, N,dim⟩
  intro n hn
  obtain ⟨a,b,c,_⟩ := hN n hn
  rw [Polynomial.eval_add,a,b,c,dim n hn,Nat.cast_add]

theorem twisted_free (O G : E.Modules) (t : ℕ)
    [∀ n, Module K Γ((T n).obj O, ⊤)] [∀ n, Module K Γ((T n).obj G, ⊤)]
    [∀ n, FiniteDimensional K Γ((T n).obj O, ⊤)]
    (split : ∀ n, Γ((T n).obj G, ⊤) ≃ₗ[K] (Fin t → Γ((T n).obj O, ⊤)))
    (P Q : Polynomial ℚ)
    (ho : ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) = (finrank K Γ((T n).obj O, ⊤) : ℚ))
    (hg : ∀ᶠ n : ℕ in atTop, Q.eval (n : ℚ) = (finrank K Γ((T n).obj G, ⊤) : ℚ)) :
    Q = t • P := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ho.and hg)
  apply tail_unique _ _ N
  intro n hn
  have ev : ∀ u : ℕ, (u • P).eval (n : ℚ) = (u : ℚ) * P.eval (n : ℚ) := by
    intro u
    induction u with
    | zero => simp
    | succ u ih => rw [succ_nsmul, Polynomial.eval_add, ih, Nat.cast_succ, add_mul, one_mul]
  rw [ev, (hN n hn).1, (hN n hn).2, (split n).finrank_eq, Module.finrank_pi_fintype]
  simp

end Q473.CE74.Hilbert2574
