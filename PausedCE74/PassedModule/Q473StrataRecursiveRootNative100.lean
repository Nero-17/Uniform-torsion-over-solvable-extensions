import Q473StrataTowerBoundNative99
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
def recursiveRootNative100 (n : ℕ) : List ℕ → Type → Prop
  | [], O => Finite O ∧ Nat.card O ≤ n
  | d :: ds, O => ∃ (L : Type) (_inst : Field L) (p : Polynomial L) (select : O → L),
      p ≠ 0 ∧ p.natDegree ≤ d ∧ (∀ a, p.IsRoot (select a)) ∧
      ∀ t, p.IsRoot t → recursiveRootNative100 n ds {a : O // select a = t}

theorem recursiveRootBoundNative100 (n : ℕ) (ds : List ℕ) (O : Type)
    (cert : recursiveRootNative100 n ds O) : Finite O ∧ Nat.card O ≤ ds.prod * n := by
  induction ds generalizing O with
  | nil =>
    rw [recursiveRootNative100] at cert
    simpa using cert
  | cons d ds ih =>
    rw [recursiveRootNative100] at cert
    obtain ⟨L,inst,p,select,hp,hd,hr,hfib⟩ := cert
    obtain ⟨hf,hc⟩ := rationalSelectorBoundNative94 p hp select hr (ds.prod * n)
      (fun t ht => ih _ (hfib t ht))
    rw [List.prod_cons, mul_assoc]
    exact ⟨hf,hc.trans (Nat.mul_le_mul_right _ hd)⟩
#print axioms recursiveRootBoundNative100
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
