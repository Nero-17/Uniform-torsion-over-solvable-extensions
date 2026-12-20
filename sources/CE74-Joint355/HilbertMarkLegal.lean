import HilbertMarkedQuery

namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] {r m N : ℕ} [NeZero N]

def hilbertMarkValid (one : R) (rest : Query R I)
    (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r)) (level : ℕ)
    (origin : Fin r → I) (mark : Fin (m+m) → Fin r → I)
    (z : Fin (m+m) → Fin (m+m) → R) (A : Fin (m+m) → Fin r → Fin r → I) :
    Query R I :=
  .both rest (.both (markedTorsion one P G level origin mark)
    (eachQuery one fun i => eachQuery one fun j =>
      .atom (thetaTest one (z i j) (A i) (A j))))

theorem hilbertMarkLegal (one : R) (rest : Query R I)
    (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r))
    (origin : Fin r → I) (mark : Fin (m+m) → Fin r → I)
    (c : R → k) (S : Set (Fin r → Ω)) [AddCommGroup S]
    (points : ∀ v, v ∈ S ↔ normalized v ∧ holds c P v)
    (graph : ∀ a b d : S, holds c G (triple a.val b.val d.val) ↔ a + b = d)
    (x : I → Ω) (ζ : Ω) (w : torsionPoints N S →+ torsionPoints N S →+ ZMod N)
    (b : Fin (m+m) → torsionPoints N S)
    (zero : x ∘ origin = (0 : S).val) (coords : ∀ i, x ∘ mark i = (b i).val.val)
    (pair : ∀ i j, w (b i) (b j) = symplecticEntry N i j)
    (z : Fin (m+m) → Fin (m+m) → R)
    (std : ∀ i j, algebraMap k Ω (c (z i j)) = standardPowers ζ N i j)
    (A : Fin (m+m) → Fin r → Fin r → I)
    (U : Fin (m+m) → Matrix (Fin r) (Fin r) Ω)
    (entries : ∀ i, (Matrix.of fun a d => x (A i a d)) = U i)
    (comm : ∀ i j, U i * U j = (ζ ^ (w (b i) (b j)).val)^2 • (U j * U i)) :
    holds c (hilbertMarkValid one rest P G N origin mark z A) x ↔ holds c rest x := by
  simp only [hilbertMarkValid, holds, eachQuery_spec]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
  · exact (markedTorsion_spec one P G N origin mark c S points graph x).mpr
      ⟨zero, fun i => (b i).val, fun i => ⟨coords i, (b i).property⟩⟩
  · intro i j
    rw [thetaTest_spec, entries i, entries j, comm i j, pair i j, std i j]
    <;> rfl

#print axioms hilbertMarkLegal
end Q473Plus.Effect.Atlas.Query
