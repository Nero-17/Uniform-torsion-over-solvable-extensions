import PowerFrame99
namespace Cartier473

theorem powerTransport99 {L : Type*} [AddCommGroup L]
    (P : AddSubgroup L) (inv : L →+ L)
    (hinv : ∀ x ∈ P, inv x = -x)
    (a b : L) (ha : inv a = a) (hb : inv b = b) (hab : a - b ∈ P)
    (N : ℕ) {k : Type*} [Field k] (V : L → Type*)
    [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
    {ι : Type*} (A : Module.Basis ι k (V ((2*N) • a)))
    (B : Module.Basis ι k (V ((2*N) • b)))
    (ev : V ((2*N) • b) →ₗ[k] k) (hne : ev ≠ 0) :
    ∃ T : V ((2*N) • a) ≃ₗ[k] V ((2*N) • b),
      (∀ i, T (A i) = B i) ∧
      ∀ c : kˣ, (fun i => ev (B i)) ≠ 0 ∧
        (fun i => ((c : k) • (ev.comp T.toLinearMap)) (A i)) =
          (c : k) • (fun i => ev (B i)) ∧
        (fun i => ((c : k) • (ev.comp T.toLinearMap)) (A i)) ≠ 0 := by
  have transport : ∀ u v : L, u = v →
      ∀ (D : Module.Basis ι k (V u)) (E : Module.Basis ι k (V v)),
      ∃ T : V u ≃ₗ[k] V v, ∀ i, T (D i) = E i := by
    intro u v h
    subst v
    intro D E
    exact ⟨D.equiv E (Equiv.refl ι), fun i => by simp⟩
  obtain ⟨T, hT⟩ := transport _ _
    ((thetaDifference94 P inv hinv a b ha hb hab).2.2 N) A B
  exact ⟨T, hT, powerEval99 A B T hT ev hne⟩

end Cartier473
