import Mathlib
import Q473.Division.Tower
import Q473.Division.Cofinal
import Q473.Division.Cyclotomic
import Q473.Division.ProExtension

namespace Q473.Division

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

theorem image_iInf_attained {B : Type*} [Group B] (ρ : G →* B)
    (hopen : ∀ S : Set B, IsOpen (ρ ⁻¹' S))
    (N : ℕ → Subgroup G) (hN : Antitone N) (hclosed : ∀ i, IsClosed (N i : Set G)) :
    ∃ n, (N n).map ρ ≤ (⨅ i, N i).map ρ := by
  obtain ⟨n, hn⟩ := exists_level_le_open N hN hclosed
    (((⨅ i, N i).map ρ).comap ρ) (hopen _) (Subgroup.le_comap_map _ _)
  exact ⟨n, Subgroup.map_le_iff_le_comap.mpr hn⟩

theorem cyclotomic_levels_iff {p : ℕ} [Fact p.Prime] {T : ℕ → Type*}
    (χ : G →* (ZMod p)ˣ) (ψ : ∀ n : ℕ, G →* (ZMod (p^(n+1)))ˣ)
    (hψ : ∀ n, (ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero n))).comp (ψ n) = χ)
    (hanti : Antitone fun n => (ψ n).ker)
    (hclosed : ∀ n, IsClosed ((ψ n).ker : Set G))
    (ρ : ∀ n, G →* Equiv.Perm (T n))
    (hopen : ∀ n (S : Set (Equiv.Perm (T n))), IsOpen ((ρ n) ⁻¹' S)) :
    LevelProP p χ ρ ↔ ∀ n, IsPGroup p ((⨅ i, (ψ i).ker).map (ρ n)) := by
  constructor
  · intro hp n
    apply pgroup_of_restriction (ρ n) _ (hp n)
    refine le_trans (iInf_le (fun i => (ψ i).ker) 0) ?_
    intro s hs
    rw [← hψ 0, MonoidHom.mem_ker, MonoidHom.comp_apply,
      MonoidHom.mem_ker.mp hs, map_one]
  · intro hp n
    obtain ⟨i, hi⟩ := image_iInf_attained (ρ n) (hopen n)
      (fun j => (ψ j).ker) hanti hclosed
    apply isPGroup_map_of_inf_ker χ.ker (ψ i) (ρ n)
      (isPGroup_cyclotomic_ker_map p i (ψ i) χ (hψ i))
    exact pgroup_of_restriction (ρ n) inf_le_right (pgroup_of_subgroup hi (hp n))

end Q473.Division
