import SearchLift19Wide
import Q473StrataRootDegreeNative108
import Q473StrataSelectedVectorNative108
import Q473StrataRegularRootNative94
namespace Q473Plus.Effect.FiniteProof
open Degree SearchProgramRoot Extend19 Payload.GeometricFamily Lift19 Payload.GeometricFamily.Ranked

theorem rootTablesNative108 {α : Type} (occ : α → ℕ → Prop) (a : α) (d : ℕ) (b : α)
     {B X C Y K Ω : Type} [Field K] [CharZero K]
      [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
      [DecidableEq B] [DecidableEq X] [DecidableEq C] [DecidableEq Y]
      [Encodable (X → K)] (e : ℕ ≃ (Fin 1 → K))
      (c c' : ℕ → K) (p q : List (EquationCode (B ⊕ X)))
      (p' q' : List (EquationCode (C ⊕ Y)))
      (src : occ a = tableOcc c p q) (dst : occ b = tableOcc c' p' q')
      (base : C ≃ B ⊕ Fin 1) (point : Y ≃ X)
      (P : (B → K) → Polynomial K) (select : (B → K) → (X → K) → K)
      (hp : ∀ u, (P u).Monic) (hd : ∀ u, (P u).natDegree ≤ d)
      (root : ∀ u x, satisfies (p.map (decodeEquation c)) (q.map (decodeEquation c))
        (Sum.elim u x) → (P u).IsRoot (select u x))
      (inside : ∀ u x, satisfies (p.map (decodeEquation c)) (q.map (decodeEquation c))
        (Sum.elim u x) → satisfies (p'.map (decodeEquation c')) (q'.map (decodeEquation c'))
          (Sum.elim (Sum.elim u (fun _ : Fin 1 => select u x) ∘ base) (x ∘ point))) :
      Branches19Tables occ a d b ∧ ∀ m, occ a m → sampleCheck occ m (.branches d b) := by
  suffices w : Branches19Tables occ a d b from ⟨w, branches19Sample w⟩
  let charts : (B → K) → (X → K) →
      List (List (MvPolynomial (Fin 1) K) × List (MvPolynomial (Fin 1) K)) :=
    fun u x => [([MvPolynomial.X (0 : Fin 1) - MvPolynomial.C (select u x)], [])]
  refine Branches19Tables.checked e c c' p q p' q' src dst
    (fun u (y : Fin 1 → Ω) => ((P u).map (algebraMap K Ω)).IsRoot (y 0))
    charts base point (fun u => rootDegreeNative108 (Ω := Ω) (P u) (hp u) d (hd u)) ?_
  intro u x hx
  have hg : ∀ y : Fin 1 → Ω, Lift19.chartGraph (charts u x) y ↔
      y 0 = algebraMap K Ω (select u x) := by
    intro y
    simp [Lift19.chartGraph, charts, sub_eq_zero]
  obtain ⟨hu, hr⟩ := selectedVectorNative108 (select u x) _ hg
  refine ⟨hu, ?_, ?_⟩
  · intro y hy
    change ((P u).map (algebraMap K Ω)).IsRoot (y 0)
    rw [(hg y).mp hy]
    exact regularRootNative94 (RingHom.id K) (algebraMap K Ω) (algebraMap K Ω)
      rfl (P u) (select u x) (by rw [← Polynomial.eval_map, Polynomial.map_id]; exact root u x hx)
  · intro z hz
    rw [hr z hz]
    exact inside u x hx

end Q473Plus.Effect.FiniteProof
