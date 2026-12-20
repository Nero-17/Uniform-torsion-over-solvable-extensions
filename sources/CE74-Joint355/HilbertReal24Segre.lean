import HilbertDegree

namespace Q473Plus.Effect.Payload
open Atlas RankTables RankTables.StandardChart

variable {V : Type} [AddCommGroup V]

/-- Restrict the three product factors to the graph of addition. -/
def hilbertSegreGraph : (V × V) →+ V × V × V where
  toFun p := (p.1, p.2, p.1 + p.2)
  map_zero' := by simp
  map_add' p q := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · exact add_add_add_comm p.1 q.1 p.2 q.2

/-- The two projections recover the original point. -/
theorem hilbertSegreGraph_injective :
    Function.Injective (hilbertSegreGraph (V := V)) := by
  intro p q h
  exact congrArg (fun z : V × V × V => (z.1, z.2.1)) h

/-- Dual restriction sends the third coordinate to both summands. -/
def hilbertSegreDual : (V × V × V) →+ V × V where
  toFun p := (p.1 + p.2.2, p.2.1 + p.2.2)
  map_zero' := by simp
  map_add' p q := by
    apply Prod.ext
    · exact add_add_add_comm p.1 q.1 p.2.2 q.2.2
    · exact add_add_add_comm p.2.1 q.2.1 p.2.2 q.2.2

theorem hilbertSegreDual_pairing {W : Type} [AddCommGroup W]
    (pair : V →+ V →+ W) (u : V × V × V) (p : V × V) :
    pair (hilbertSegreDual u).1 p.1 + pair (hilbertSegreDual u).2 p.2 =
      pair u.1 (hilbertSegreGraph p).1 + pair u.2.1 (hilbertSegreGraph p).2.1 +
        pair u.2.2 (hilbertSegreGraph p).2.2 := by
  change pair (u.1 + u.2.2) p.1 + pair (u.2.1 + u.2.2) p.2 =
    pair u.1 p.1 + pair u.2.1 p.2 + pair u.2.2 (p.1 + p.2)
  simp only [map_add, AddMonoidHom.add_apply]
  abel

def hilbertSegreKernelEquiv (s : ℤ) :
    {p : V × V // hilbertSegreDual (s • hilbertSegreGraph p) = 0} ≃
      HilbertGraphKernel V s where
  toFun p := ⟨p.val, congrArg Prod.fst p.property, congrArg Prod.snd p.property⟩
  invFun p := ⟨p.val, Prod.ext p.property.1 p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem hilbertSegreKernel_degree {a : ℕ}
    (torsion : ∀ s : ℤ, 0 < s → (Nat.card (HilbertTorsion V s) : ℤ) = s^(2*a))
    (s : ℤ) (pos : 0 < s) :
    (Nat.card {p : V × V // hilbertSegreDual (s • hilbertSegreGraph p) = 0} : ℤ) =
      (graphPolarMatrix s).det^(2*a) := by
  rw [Nat.card_congr (hilbertSegreKernelEquiv (V := V) s)]
  exact hilbert_graph_kernel_degree V torsion s pos

end Q473Plus.Effect.Payload
