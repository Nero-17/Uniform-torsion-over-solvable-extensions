import SearchProgramRootList
import SearchProgramBatchCount
import SearchProgramBatchRoots
namespace Q473Plus.Effect.FiniteProof
open Machine Degree Payload.GeometricFamily SearchProgramRoot
variable {α I : Type} [DecidableEq α] [Encodable α] [Encodable I]
    (tag : ℕ → α) (D : ℕ)

def batchRoot (i : I) (e : ℕ) : α :=
  if h : 1 ≤ e ∧ e ≤ D then tag (label (index i e h.1 h.2)) else tag 0

theorem batchPreparedCount [Fintype I] {K : Type} [Field K] [CharZero K]
    {T : I → Type} [∀ i, Finite (T i)]
    (eqs : ∀ i, Set (MvPolynomial (T i) K))
    (l : List I) (allI : ∀ i, i ∈ l)
    (verify : α → Instruction α → ℕ → Bool)
    (good : α → Prop) (rank : α → ℕ × ℕ)
    (step : ∀ x, good x → Preparation verify good rank (rank x) x)
    (initial : ∀ x ∈ (labels l D).map tag, good x)
    (occ : α → ℕ → Prop)
    (same : ∀ n (a : Ranked K), rootFamily eqs D n = some a →
      ∀ m, a.family.occurs m → occ (tag n) m)
    (safe : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
    {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    (hd : Module.finrank K L ≤ D) {Y : Type}
    (chart : (Σ i, points (eqs i) L) → Y) (cover : Function.Surjective chart) :
    Finite Y ∧ Nat.card Y ≤ batchProgramBound (batchRoot (I := I) tag D) D
      (post (parseCode verify)
        (preparationBatchTicket verify good rank step ((labels l D).map tag) initial).val []) := by
  refine batchProgramCount (batchRoot tag D) D _ eqs ?_ hd chart cover
  intro i e lo hi m hm
  rw [batchRoot,dif_pos (And.intro lo hi)]
  exact preparationBatchBound verify good rank occ safe step ((labels l D).map tag) initial _
    (List.mem_map.mpr ⟨_,index_mem l allI i e lo hi,rfl⟩) m
    (same _ _ (recover eqs i e lo hi) m hm)

#print axioms batchPreparedCount
end Q473Plus.Effect.FiniteProof
