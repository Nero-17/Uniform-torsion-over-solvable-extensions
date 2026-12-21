import TowerBranches

namespace Q473Plus.Cad

open scoped Classical

/- Refine the ambient charts by the complements of the two closed
parts of the boundary. Off the entire boundary the pullback is a unit. -/
def towerVol24Refined {X I : Type} (U : I → Set X) (M N : Set X)
    (a : I × Bool) : Set X :=
  U a.1 ∩ (if a.2 = true then Nᶜ else Mᶜ)

def towerVol24Equation {X I : Type} {R : X → Type} [∀ x, CommRing (R x)]
    (f : I → ∀ x, R x) (a : I × Bool) (x : X) : R x :=
  if a.2 = true then f a.1 x else 1

theorem tower_vol24_branch_local {X I : Type} [TopologicalSpace X]
    (U : I → Set X) (op : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (M N : Set X) (cm : IsClosed M) (cn : IsClosed N) (apart : Disjoint M N)
    {R : X → Type} [∀ x, CommRing (R x)] (f : I → ∀ x, R x)
    (reg : ∀ i x, x ∈ U i → ∀ y : R x, f i x * y = 0 → y = 0)
    (off : ∀ i x, x ∈ U i → x ∉ M → x ∉ N → IsUnit (f i x))
    (glue : ∀ i j x, x ∈ U i → x ∈ U j →
      ∃ u : (R x)ˣ, f i x = ↑u * f j x) :
    (∀ a, IsOpen (towerVol24Refined U M N a)) ∧
    (∀ x, ∃ a, x ∈ towerVol24Refined U M N a) ∧
    (∀ a x, x ∈ towerVol24Refined U M N a →
      ∀ y : R x, towerVol24Equation f a x * y = 0 → y = 0) ∧
    (∀ a b x, x ∈ towerVol24Refined U M N a → x ∈ towerVol24Refined U M N b →
      ∃ u : (R x)ˣ, towerVol24Equation f a x = ↑u * towerVol24Equation f b x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨i, _ | _⟩
    · simpa [towerVol24Refined] using (op i).inter cm.isOpen_compl
    · simpa [towerVol24Refined] using (op i).inter cn.isOpen_compl
  · intro x
    obtain ⟨i, hi⟩ := cover x
    by_cases h : x ∈ M
    · have hn : x ∉ N := fun hx => Set.disjoint_left.mp apart h hx
      exact ⟨(i, true), by simp [towerVol24Refined, hi, hn]⟩
    · exact ⟨(i, false), by simp [towerVol24Refined, hi, h]⟩
  · rintro ⟨i, _ | _⟩ x hx y
    · simp [towerVol24Equation]
    · simpa [towerVol24Equation] using reg i x hx.1 y
  · rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ x hi hj <;>
      simp only [towerVol24Refined, towerVol24Equation, Bool.false_eq_true,
        if_false, if_true, Set.mem_inter_iff, Set.mem_compl_iff] at hi hj ⊢
    · exact ⟨1, by simp⟩
    · obtain ⟨u, hu⟩ := off j x hj.1 hi.2 hj.2
      exact ⟨u⁻¹, by rw [← hu]; simp⟩
    · obtain ⟨u, hu⟩ := off i x hi.1 hj.2 hi.2
      exact ⟨u, by rw [mul_one, hu]⟩
    · exact glue i j x hi.1 hj.1

#print axioms tower_vol24_branch_local
end Q473Plus.Cad
