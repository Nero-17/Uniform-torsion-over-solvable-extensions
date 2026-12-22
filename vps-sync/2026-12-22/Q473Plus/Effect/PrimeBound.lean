import Q473Plus.Effect.Multiplier

namespace Q473Plus.Effect.Atlas.Query

def primeDegreeCap (n d : ℕ) : ℕ := (2*n*d)^(n^3*2^(6*n^2))

/-- William Simmons and Henry Towsner, Explicit polynomial bounds on prime ideals
in polynomial rings over fields, arXiv:1808.04805v2, p. 2, Theorem 1.1 and
Corollary 1.2, with the larger explicit bound in place of their b(n,d). -/
def SimmonsTowsner (Ω : Type) [Field Ω] : Prop :=
  ∀ {n d : ℕ}, 0 < n → 0 < d → ∀ I : Ideal (MvPolynomial (Fin n) Ω), I ≠ ⊤ →
    (∃ S : Set (MvPolynomial (Fin n) Ω), Ideal.span S = I ∧ ∀ p ∈ S, p.totalDegree ≤ d) →
    (∀ f g : MvPolynomial (Fin n) Ω, f.totalDegree ≤ primeDegreeCap n d →
      g.totalDegree ≤ primeDegreeCap n d → f * g ∈ I → f ∈ I ∨ g ∈ I) → I.IsPrime

variable {Ω : Type} [Field Ω]

theorem prime_bound (ref : SimmonsTowsner Ω) {n d m : ℕ} (hn : 0 < n) (hd : 0 < d)
    (g : Fin m → MvPolynomial (Fin n) Ω) (hg : ∀ i, (g i).totalDegree ≤ d) :
    let I := Ideal.span (Set.range g)
    let B := primeDegreeCap n d
    I.IsPrime ↔ I ≠ ⊤ ∧ ∀ u v : Fin ((B+1)^n) → Ω,
      coefficientPolynomial n B u * coefficientPolynomial n B v ∈ I →
      coefficientPolynomial n B u ∈ I ∨ coefficientPolynomial n B v ∈ I := by
  intro I B
  constructor
  · intro h
    exact ⟨h.ne_top, fun _ _ hmul => h.mem_or_mem hmul⟩
  · rintro ⟨proper, test⟩
    refine ref hn hd I proper ⟨Set.range g, rfl, ?_⟩ ?_
    · rintro _ ⟨i, rfl⟩
      exact hg i
    · intro f p hf hp
      obtain ⟨u, rfl⟩ := multiplier_complete f hf
      obtain ⟨v, rfl⟩ := multiplier_complete p hp
      exact test u v

end Q473Plus.Effect.Atlas.Query

