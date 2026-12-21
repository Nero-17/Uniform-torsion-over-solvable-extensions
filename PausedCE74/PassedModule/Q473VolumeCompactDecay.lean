import Q473VolumeCompactEscape
import Q473VolumeCosetFixedSheetLimit
open Filter Topology Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad

private theorem volume_compact_mem_fixed {D : Type} [Fintype D]
    (σ : Equiv.Perm D) (k : ℕ) (x : D) (hx : x ∈ fixedSheets σ k) :
    (σ ^ k) x = x := (Finset.mem_filter.mp hx).2

theorem volume_compact_decay {G P : Type} [Group G] [Group P]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (N : ℕ → Subgroup G) [∀ n, Fintype (G ⧸ N n)]
    (anti : Antitone N) (hc : ∀ n, IsClosed (N n : Set G))
    (π : G →* P) (kernel : ∀ x : G, (∀ n, x ∈ N n) → π x = 1)
    (g : G) (k : ℕ) (hg : π g ^ k ≠ 1) :
    Tendsto (fun n => ((fixedSheets (MulAction.toPermHom G (G ⧸ N n) g) k).card : ℝ) /
      Fintype.card (G ⧸ N n)) atTop (𝓝 0) := by
  have escape := volume_compact_escape N anti hc π kernel (g ^ k)
    (by rw [map_pow]; exact hg)
  apply tendsto_const_nhds.congr'
  filter_upwards [escape] with n hn
  have empty : fixedSheets (MulAction.toPermHom G (G ⧸ N n) g) k = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    have fixed : ((MulAction.toPermHom G (G ⧸ N n) g) ^ k) d = d :=
      volume_compact_mem_fixed _ _ _ hd
    rw [← map_pow] at fixed
    change (g ^ k) • d = d at fixed
    clear hd
    induction d using QuotientGroup.induction_on with
    | _ x =>
      change ((g ^ k * x : G) : G ⧸ N n) = (x : G ⧸ N n) at fixed
      exact hn x (QuotientGroup.eq.mp fixed.symm)
  simp only [empty, Finset.card_empty, Nat.cast_zero, zero_div]

#print axioms volume_compact_decay
end Q473Plus.Cad