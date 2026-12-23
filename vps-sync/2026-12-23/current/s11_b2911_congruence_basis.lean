import Mathlib

namespace Q473.CE74.Congruence2911
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (ρ : G →* (Matrix ι ι ℤ_[p])ˣ)

noncomputable def reduction (k : ℕ) : G →* (Matrix ι ι (ZMod (p ^ k)))ˣ :=
  (Units.map ((PadicInt.toZModPow k).mapMatrix).toMonoidHom).comp ρ

noncomputable def level (j : ℕ) : Subgroup G := (reduction ρ (j+1)).ker

instance normal (j : ℕ) : (level ρ j).Normal := by
  unfold level
  infer_instance

def entries (x : G) : ι → ι → ℤ_[p] := fun i j => (ρ x).val i j

theorem red_eq (k : ℕ) (x y : G) :
    reduction ρ k x = reduction ρ k y ↔ ∀ i j,
      PadicInt.toZModPow k (entries ρ x i j) =
      PadicInt.toZModPow k (entries ρ y i j) := by
  constructor
  · intro h i j
    exact congrArg (fun u : (Matrix ι ι (ZMod (p ^ k)))ˣ => u.val i j) h
  · intro h
    apply Units.ext
    exact Matrix.ext h

theorem descend {k l : ℕ} (h : k ≤ l) {x y : G}
    (e : reduction ρ l x = reduction ρ l y) :
    reduction ρ k x = reduction ρ k y := by
  apply (red_eq ρ k x y).mpr
  intro i j
  rw [← PadicInt.cast_toZModPow k l h (entries ρ x i j),
      ← PadicInt.cast_toZModPow k l h (entries ρ y i j),
      (red_eq ρ l x y).mp e i j]

theorem basis (faithful : Function.Injective ρ)
    (hc : ∀ i j, Continuous (fun x => (ρ x).val i j)) :
    (∀ j, IsOpen (level ρ j : Set G)) ∧ Antitone (level ρ) ∧
    (∀ V ∈ 𝓝 (1 : G), ∃ j, (level ρ j : Set G) ⊆ V) := by
  have cont : Continuous (entries ρ) :=
    continuous_pi fun i => continuous_pi fun j => hc i j
  have inj : Function.Injective (entries ρ) := by
    intro x y h
    apply faithful
    apply Units.ext
    exact Matrix.ext fun i j => congrFun (congrFun h i) j
  have mem (k : ℕ) (x : G) :
      x ∈ level ρ k ↔ reduction ρ (k+1) x = reduction ρ (k+1) 1 := by
    rw [map_one]
    exact MonoidHom.mem_ker
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have aux (x : G) (a b : ι) :
        PadicInt.toZModPow (j+1) (entries ρ x a b) =
          PadicInt.toZModPow (j+1) (entries ρ 1 a b) ↔
        ‖entries ρ x a b - entries ρ 1 a b‖ <
          (p : ℝ) ^ (-((j+1 : ℕ) : ℤ) + 1) := by
      rw [← PadicInt.norm_le_pow_iff_norm_lt_pow_add_one,
        PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
        RingHom.mem_ker, map_sub, sub_eq_zero]
    change IsOpen {x | x ∈ level ρ j}
    simp only [mem, red_eq, aux, Set.setOf_forall]
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
    have h : Continuous (fun x => entries ρ x a b) := hc a b
    exact isOpen_lt (h.sub continuous_const).norm continuous_const
  · intro i j hij x hx
    exact (mem i x).mpr (descend ρ (Nat.succ_le_succ hij) ((mem j x).mp hx))
  · intro V hV
    obtain ⟨W, hWV, ho, hw⟩ := mem_nhds_iff.mp hV
    have closed := (ho.isClosed_compl.isCompact.image cont).isClosed
    have outside : entries ρ 1 ∈ (entries ρ '' Wᶜ)ᶜ := by
      rintro ⟨x, hx, e⟩
      exact hx ((inj e).symm ▸ hw)
    obtain ⟨ε, he, sub⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds outside)
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p he
    refine ⟨k, ?_⟩
    intro x hx
    have e := (red_eq ρ k x 1).mp (descend ρ (Nat.le_succ k) ((mem k x).mp hx))
    apply hWV
    by_contra hn
    refine (@sub (entries ρ x) ?_) ⟨x, hn, rfl⟩
    rw [Metric.mem_ball, dist_pi_lt_iff he]
    intro i
    rw [dist_pi_lt_iff he]
    intro j
    apply lt_of_le_of_lt _ hk
    rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
      ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, e i j, sub_self]

end Q473.CE74.Congruence2911
