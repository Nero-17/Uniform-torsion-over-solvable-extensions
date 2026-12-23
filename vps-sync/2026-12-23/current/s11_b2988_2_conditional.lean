import Mathlib

namespace Q473.CE74

/-- In vector coordinates on the twist, use a nonempty principal open
inside the free locus. The marking torsor and the descent comparison
are parameters of this conditional statement. -/
theorem marking_twist_s11_b2988_2_conditional
    {K ι F T M U Q : Type*} [Field K] [Infinite K] [Fintype ι]
    [Group F] [Finite F] [Nonempty T] [MulAction F T]
    [MulAction F M] [MulAction F U]
    (trans : ∀ t t' : T, ∃ a : F, a • t = t')
    (mark : T → M) (hm : ∀ a : F, ∀ t, mark (a • t) = a • mark t)
    (p : MvPolynomial ι K) (hp : p ≠ 0)
    (untwist : ∀ x : ι → K, MvPolynomial.eval x p ≠ 0 →
      {f : T → U // ∀ a : F, ∀ t, f (a • t) = a • f t})
    (quot : M → U → Q)
    (diag : ∀ (a : F) m u, quot (a • m) (a • u) = quot m u)
    (original : Q → Prop)
    (comparison : ∀ f : T → U, (∀ a : F, ∀ t, f (a • t) = a • f t) →
      ∀ t, original (quot (mark t) (f t))) :
    ∃ f : T → U, (∀ a : F, ∀ t, f (a • t) = a • f t) ∧
      ∃ q : Q, original q ∧ ∀ t, quot (mark t) (f t) = q := by
  have point : ∃ x : ι → K, MvPolynomial.eval x p ≠ 0 := by
    by_contra! h
    apply hp
    apply MvPolynomial.funext
    intro x
    rw [h x, map_zero]
  obtain ⟨x, hx⟩ := point
  obtain ⟨f, hf⟩ := untwist x hx
  obtain ⟨t⟩ := ‹Nonempty T›
  refine ⟨f, hf, quot (mark t) (f t), comparison f hf t, ?_⟩
  intro t'
  obtain ⟨a, rfl⟩ := trans t t'
  rw [hm, hf, diag]

end Q473.CE74
