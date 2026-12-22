import Q473Plus.Effect.StdGrassSingle
import Q473Plus.Effect.StdGrassReindex
import Q473Plus.Effect.StdDenominators
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {m n l : ℕ} (S : StandardChart m)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω] [IsAlgClosed Ω] (c : ℕ → k)

theorem grass_eval {p a b : ℕ} (e : (Fin a × Fin a) ⊕ (Fin b × Fin b) ≃ Fin p)
    (ts : GrassTerms a) (x : Fin p → Ω) :
    aeval x ((grassReindex e (clearSparse ts)).map fun t => C (t.1 : k) * ∏ j, X j ^ t.2 j).sum = 0 ↔
      (ts.map fun t => (t.1 : Ω) * ∏ j, x (e (.inl j)) ^ t.2 j).sum = 0 := by
  rw [clearSparse_spec ts (fun j => x (e (.inl j))), ← grassReindex_spec e _ x]
  simp [map_list_sum, List.map_map, Function.comp_def]

variable (F : Fin n → GrassTerms S.matrix.a) (G : Fin l → GrassTerms S.matrix.b)
    (u v : ℕ)

def grassRaw : S.Raw where
  count := n+l
  codimX := u
  codimG := v
  equations := fun i => Sum.elim
    (fun j => grassReindex S.matrix.slots (clearSparse (F j)))
    (fun j => grassReindex ((Equiv.sumComm _ _).trans S.matrix.slots) (clearSparse (G j)))
    (finSumFinEquiv.symm i)

set_option maxHeartbeats 4000000 in
def grassHilbertEquations (hc : c 0 = 1) (hu : u < embeddingRank m) (hv : v < graphWidth m)
    (H J : ℕ → ℕ) (hq : H S.d = S.q) (ht : J S.e = S.t)
    (hx : GrassSpec Ω (embeddingRank m) S.d S.q H F)
    (hy : GrassSpec Ω (graphWidth m) S.e S.t J G) :
    S.HilbertEquations (Ω := Ω) (S.grassRaw F G u v) c where
  H := H
  G := J
  q := hq
  t := ht
  codimX := hu
  codimG := hv
  equations := by
    intro x a b
    have left := GrassSpec.apply_chart c hc _ _ _ _ _ hx S.matrix.left x a
    have right := GrassSpec.apply_chart c hc _ _ _ _ _ hy S.matrix.right x b
    refine Iff.trans ?_ (and_congr left right)
    constructor
    · intro h
      constructor
      · intro i
        apply (grass_eval (k := k) S.matrix.slots (F i) x).mp
        simpa only [grassRaw, Equiv.symm_apply_apply, Sum.elim_inl] using h (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin l))
      · intro i
        apply (grass_eval (k := k) ((Equiv.sumComm _ _).trans S.matrix.slots) (G i) x).mp
        simpa only [grassRaw, Equiv.symm_apply_apply, Sum.elim_inr] using h (finSumFinEquiv (Sum.inr i : Fin n ⊕ Fin l))
    · rintro ⟨p,q⟩ i
      obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin l ≃ Fin (n+l)).surjective i
      cases j with
      | inl j =>
        simp only [grassRaw, Equiv.symm_apply_apply, Sum.elim_inl]
        exact (grass_eval (k := k) S.matrix.slots (F j) x).mpr (p j)
      | inr j =>
        simp only [grassRaw, Equiv.symm_apply_apply, Sum.elim_inr]
        exact (grass_eval (k := k) ((Equiv.sumComm _ _).trans S.matrix.slots) (G j) x).mpr (q j)
end Q473Plus.Effect.RankTables.StandardChart

