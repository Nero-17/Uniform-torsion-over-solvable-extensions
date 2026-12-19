import Mathlib

namespace Q473.Division

variable {G : Type*} [Group G] {T U : ℕ → Type*}
  (ρ : ∀ n, G →* Equiv.Perm (T n))

/-- The source level may depend on the target level, for instance when the
degree of the chosen polarization is divisible by the residue characteristic. -/
theorem iInf_ker_le_of_surjective_pairing
    (χ : ∀ n, G →* Equiv.Perm (U n))
    (h : ∀ n, ∃ (m : ℕ) (e : T m → T m → U n),
      (∀ z, ∃ x y, e x y = z) ∧
      ∀ g x y, e (ρ m g x) (ρ m g y) = χ n g (e x y)) :
    (⨅ n, (ρ n).ker) ≤ ⨅ n, (χ n).ker := by
  intro g hg
  refine Subgroup.mem_iInf.mpr fun n => MonoidHom.mem_ker.mpr ?_
  obtain ⟨m, e, hsurj, hequiv⟩ := h n
  have hfix : ρ m g = 1 := MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hg m)
  apply Equiv.ext
  intro z
  obtain ⟨x, y, rfl⟩ := hsurj z
  rw [← hequiv, hfix]
  rfl

/-- To test an action by group automorphisms it suffices to fix a generating
set of pairing values. The pairing need not be surjective. -/
theorem iInf_ker_le_of_generating_pairing [∀ n, Group (U n)]
    (χ : ∀ n, G →* MulAut (U n))
    (h : ∀ n, ∃ (m : ℕ) (e : T m → T m → U n),
      Subgroup.closure (Set.range fun p : T m × T m => e p.1 p.2) = ⊤ ∧
      ∀ g x y, e (ρ m g x) (ρ m g y) = χ n g (e x y)) :
    (⨅ n, (ρ n).ker) ≤ ⨅ n, (χ n).ker := by
  intro g hg
  refine Subgroup.mem_iInf.mpr fun n => MonoidHom.mem_ker.mpr ?_
  obtain ⟨m, e, hgen, hequiv⟩ := h n
  have hfix : ρ m g = 1 := MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hg m)
  have heq : (χ n g).toMonoidHom = MonoidHom.id (U n) := by
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change χ n g (e x y) = e x y
    rw [← hequiv, hfix]
    rfl
  apply DFunLike.ext
  intro z
  exact DFunLike.congr_fun heq z

/-- Recover a character from its faithful realization on the targets. This
applies, in particular, to a character with values in a commutative group. -/
theorem iInf_ker_le_of_faithful_action
    {D A : ℕ → Type*} [∀ n, Group (D n)] [∀ n, Group (A n)]
    (χ : ∀ n, G →* D n) (act : ∀ n, D n →* A n)
    (hinj : ∀ n, Function.Injective (act n))
    (h : (⨅ n, (ρ n).ker) ≤ ⨅ n, ((act n).comp (χ n)).ker) :
    (⨅ n, (ρ n).ker) ≤ ⨅ n, (χ n).ker := by
  intro g hg
  refine Subgroup.mem_iInf.mpr fun n => MonoidHom.mem_ker.mpr (hinj n ?_)
  rw [map_one]
  exact MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp (h hg) n)

end Q473.Division
