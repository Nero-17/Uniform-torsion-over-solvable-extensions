import Lattices473Filter
import Lattices473Sound
import Lattices473Unit

namespace Q473Plus.Effect.RankTables
open Matrix Module MulOpposite
open scoped TensorProduct
variable {k r n : ℕ} {R : Type} [Ring R]

def retained (c : ProductTable k) (h : ∃ m, UnitSearch.test c m = true)
    (A : Finset (Actions k r)) : List (Actions k r) :=
  (ActionBlock.block A).actions.filter (passesTable c (UnitSearch.coordinates c h))

theorem retained_sound (b : Basis (Fin k) ℤ R) (c : ProductTable k)
    (hc : ∀ i j, b i * b j = ∑ t, c i t j • b t)
    (h : ∃ m, UnitSearch.test c m = true) (A : Finset (Actions k r))
    (Y : Actions k r) (hY : Y ∈ retained c h A) :
    ∃ f : R →+* Matrix (Fin r) (Fin r) ℤ, ∀ i, f (b i) = Y i := by
  have ok := (List.mem_filter.mp hY).2
  rw [passesTable, decide_eq_true_eq] at ok
  exact actions_ringHom_exists b c hc _ (UnitSearch.coordinates_spec b c hc h) Y ok.1 ok.2

theorem retained_complete (cube : CubeMinimaReference)
    (b : Basis (Fin k) ℤ R)
    (reg : ∀ x : R, ∃ (y : R) (m : ℕ), 0 < m ∧ x*y*x = m • x)
    (c : ProductTable k) (hc : ∀ i j, b i * b j = ∑ t, c i t j • b t)
    (hr : r ≤ n) (L : Type*) [AddCommGroup L] [Module R L]
    (hL : Nonempty (L ≃+ (Fin r → ℤ))) :
    ∃ A : Finset (Actions k r), ActionBlock.block A ∈ latticeList c n ∧
      ∃ Y ∈ retained c (UnitSearch.terminates b c hc) A, ∃ E : L ≃+ (Fin r → ℤ),
        ∀ i x, E (b i • x) = Y i *ᵥ E x := by
  obtain ⟨A,ha,Y,hy,E,he⟩ := latticeList_complete cube b reg c hc hr L hL
  exact ⟨A,ha,Y,List.mem_filter.mpr ⟨hy, passesTable_of_coordinates b c hc _
    (UnitSearch.coordinates_spec b c hc _) E Y he⟩,E,he⟩

end Q473Plus.Effect.RankTables
