import Mathlib
import ThetaDifference94

namespace Cartier473

theorem powerFrame99 {L : Type*} [AddCommGroup L]
    (P : AddSubgroup L) (inv : L →+ L)
    (hinv : ∀ x ∈ P, inv x = -x)
    (a b : L) (ha : inv a = a) (hb : inv b = b) (hab : a - b ∈ P)
    (N : ℕ) {k : Type*} [Field k] (V : L → Type*)
    [∀ c, AddCommGroup (V c)] [∀ c, Module k (V c)]
    {ι : Type*} (A : Module.Basis ι k (V ((2*N) • a)))
    (B : Module.Basis ι k (V ((2*N) • b))) :
    (2*N) • a = (2*N) • b ∧
    ∃ T : V ((2*N) • a) ≃ₗ[k] V ((2*N) • b), ∀ i, T (A i) = B i := by
  refine ⟨(thetaDifference94 P inv hinv a b ha hb hab).2.2 N, ?_⟩
  exact ⟨A.equiv B (Equiv.refl ι), fun i => by simp⟩

theorem powerEval99 {k U V ι : Type*} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (A : Module.Basis ι k U) (B : Module.Basis ι k V)
    (T : U ≃ₗ[k] V) (frame : ∀ i, T (A i) = B i)
    (ev : V →ₗ[k] k) (hne : ev ≠ 0) (c : kˣ) :
    (fun i => ev (B i)) ≠ 0 ∧
    (fun i => ((c : k) • (ev.comp T.toLinearMap)) (A i)) =
      (c : k) • (fun i => ev (B i)) ∧
    (fun i => ((c : k) • (ev.comp T.toLinearMap)) (A i)) ≠ 0 := by
  have h : (fun i => ev (B i)) ≠ 0 := by
    intro he
    apply hne
    apply B.ext
    intro i
    exact congrFun he i
  have e : (fun i => ((c : k) • (ev.comp T.toLinearMap)) (A i)) =
      (c : k) • (fun i => ev (B i)) := by
    funext i
    simp [frame]
  exact ⟨h, e, e.symm ▸ smul_ne_zero c.ne_zero h⟩

end Cartier473
