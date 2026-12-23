import Mathlib
namespace Q473.CE74.Theta1127
/-- In additive Picard notation the Poincare power is independent of
the symmetric lift. Applying the translation-difference homomorphism
gives the geometric-point identity used by hilbert_theta_principal. -/
theorem hilbert_poincare_power {Pic A Dual : Type*}
    [AddCommGroup Pic] [AddCommGroup A] [AddCommGroup Dual]
    (N : ℕ) (theta other poincare : Pic)
    (torsion : (2 : ℕ) • (other - theta) = 0)
    (square : poincare = (4 : ℕ) • theta - (2 : ℕ) • theta)
    (translation : Pic →+ (A →+ Dual)) (principal : A ≃+ Dual)
    (represents : ∀ x, translation theta x = principal x) :
    N • poincare = (2*N) • theta ∧
    N • poincare = (2*N) • other ∧
    ∀ x : A, principal ((2*N) • x) = translation (N • poincare) x := by
  have double : (2 : ℕ) • other = (2 : ℕ) • theta := by
    rw [smul_sub] at torsion
    exact sub_eq_zero.mp torsion
  have power : N • poincare = (2*N) • theta := by
    rw [square, show (4 : ℕ) = 2 + 2 from rfl, add_smul, add_sub_cancel_right,
      ← mul_smul, Nat.mul_comm N 2]
  refine ⟨power, ?_, ?_⟩
  · rw [power, Nat.mul_comm 2 N, mul_smul, mul_smul, double]
  · intro x
    rw [power, map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, represents]


/-- Fibrewise Picard calculation, with constants removed by rigidification.
The geometric diagonal, doubling and inversion laws are explicit inputs. -/
theorem identify {P A D : Type*} [AddCommGroup P] [AddCommGroup A] [AddCommGroup D]
    (N : ℕ) (t u p : P) (inv dbl : P →+ P)
    (tr : P →+ (A →+ D)) (lam : A ≃+ D)
    (ht : inv t = t) (hu : inv u = u)
    (rt : ∀ x, tr t x = lam x) (ru : ∀ x, tr u x = lam x)
    (zeroLaw : ∀ v, tr v = 0 → inv v = -v)
    (diag : p = dbl t - (2 : ℕ) • t) (four : dbl t = (4 : ℕ) • t) :
    N • p = (2*N) • t ∧ N • p = (2*N) • u ∧
      ∀ x, lam ((2*N) • x) = tr (N • p) x := by
  have ker : tr (u - t) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact AddMonoidHom.ext fun x => (ru x).trans (rt x).symm
  have h := zeroLaw _ ker
  rw [map_sub, hu, ht] at h
  apply hilbert_poincare_power N t u p _ _ tr lam rt
  · rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  · rw [diag, four]

/-- The connecting homomorphism for restriction has zero target.
Lift the entire fibre basis on one chart and shrink to its open basis locus.
The geometric exact sequence, vanishing, rank and openness are inputs. -/
theorem localFrame {X K P : Type*} [TopologicalSpace X] [Field K] [AddCommGroup P]
    (N a : ℕ) (p t : P) (power : N • p = (2*N) • t)
    (V : P → X → Type*) [∀ l x, AddCommGroup (V l x)] [∀ l x, Module K (V l x)]
    (S : Type*) (ev : ∀ y, S → V (N • p) y) (x : X)
    (H : P → Type*) [∀ l, Zero (H l)]
    (delta : V (N • p) x → H (N • p))
    (exactAt : ∀ v, delta v = 0 → ∃ s, ev x s = v)
    (vanish : Subsingleton (H ((2*N) • t)))
    (rank : Nonempty (Module.Basis (Fin ((2*N)^a)) K (V ((2*N) • t) x)))
    (basisOpen : ∀ s : Fin ((2*N)^a) → S,
      IsOpen {y : X | ∃ b : Module.Basis (Fin ((2*N)^a)) K (V (N • p) y),
        ∀ i, ev y (s i) = b i}) :
    ∃ (U : Set X) (s : Fin ((2*N)^a) → S), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∃ b : Module.Basis (Fin ((2*N)^a)) K (V (N • p) y),
        ∀ i, ev y (s i) = b i := by
  haveI : Subsingleton (H (N • p)) := power.symm ▸ vanish
  have hb : Nonempty (Module.Basis (Fin ((2*N)^a)) K (V (N • p) x)) := by
    rw [power]
    exact rank
  obtain ⟨b⟩ := hb
  choose s hs using fun i => exactAt (b i) (Subsingleton.elim _ _)
  exact ⟨_, s, basisOpen s, ⟨b, hs⟩, fun _ hy => hy⟩

end Q473.CE74.Theta1127
