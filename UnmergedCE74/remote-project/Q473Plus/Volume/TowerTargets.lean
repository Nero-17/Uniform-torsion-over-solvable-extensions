import Q473Plus.Cad.Sections
import Q473Plus.Volume.GeometricTower
import Q473Plus.Volume.PluricanonicalGrowth

open Filter Set UniformBombieriLang.BirationalTypes

namespace Q473Plus.Cad

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] {K : ℕ → Type*} [∀ j, Group (K j)] [∀ j, Finite (K j)]

theorem congruence_tower_targets {p : ℕ} [Fact p.Prime]
    {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E]
    (π : ∀ j, G →* K j)
    (hm : Antitone fun j => (π j).ker)
    (hf : ∀ j y, IsClosed {x | π j x = y})
    (hs : ∀ x : G, (∀ j, π j x = 1) → x = 1)
    (σ : G →* (E ≃ₐ[k] E))
    (models : ∀ H : Subgroup G, IsClosed (H : Set G) → H.index = 0 →
      Volume.GeometricTower p (fun j => (H.map (π j)).comap (π j)) (fun j vol =>
        ∃ W : IntermediateField k E, W.FG ∧ W ≠ ⊥ ∧
          Volume.PluricanonicalGrowth k W vol ∧
          (∀ g ∈ H, ∀ x ∈ W, σ g x = x) ∧
          (∀ g ∈ (π j).ker, ∀ x ∈ W, σ g x = x)))
    (H : Subgroup G) (hc : IsClosed (H : Set G)) (hi : H.index = 0) :
    ∃ j, ∃ W : IntermediateField k E, W ≠ ⊥ ∧ GeneralType k W ∧
      ∀ g : G, π j g ∈ H.map (π j) → ∀ x ∈ W, σ g x = x := by
  classical
  let T (j : ℕ) := (H.map (π j)).comap (π j)
  have lower {i j : ℕ} (h : i ≤ j) {x y : G} (e : π j x = π j y) :
      π i x = π i y := by
    have a : x⁻¹ * y ∈ (π j).ker := by
      change π j (x⁻¹ * y) = 1
      rw [map_mul, map_inv, e, inv_mul_cancel]
    have b : π i (x⁻¹ * y) = 1 := hm h a
    rwa [map_mul, map_inv, inv_mul_eq_one] at b
  have anti : Antitone T := by
    intro i j h x hx
    obtain ⟨y, hy, e⟩ := (show π j x ∈ H.map (π j) from hx)
    exact ⟨y, hy, lower h e⟩
  have lim : ∀ x : G, (∀ j, x ∈ T j) → x ∈ H := by
    intro x hx
    choose y hy he using (show ∀ j, ∃ y ∈ H, π j y = π j x from fun j => hx j)
    obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (Filter.map y atTop)
    have hp : MapClusterPt z atTop y := hz
    have eq : z⁻¹ * x = 1 := by
      apply hs
      intro j
      have e : π j z = π j x := by
        apply (hf j (π j x)).mem_of_mapClusterPt hp
        filter_upwards [eventually_ge_atTop j] with i h
        exact lower h (he i)
      rw [map_mul, map_inv, e, inv_mul_cancel]
    rw [inv_mul_eq_one] at eq
    exact eq ▸ hc.mem_of_mapClusterPt hp (Eventually.of_forall hy)
  haveI fin : ∀ j, (T j).FiniteIndex := by
    intro j
    unfold T
    infer_instance
  have op : ∀ j, IsOpen (T j : Set G) := by
    intro j
    apply (T j).isOpen_of_isClosed_of_finiteIndex
    have ht : (T j : Set G) =
        ⋃ b ∈ (H.map (π j) : Set (K j)), {z | π j z = b} := by
      ext z
      simp [T, eq_comm]
    rw [ht]
    exact (Set.toFinite _).isClosed_biUnion fun b _ => hf j b
  have grow : Tendsto (fun j => (T j).index) atTop atTop := by
    have surj : Function.Surjective (⊤ : Subgroup G).subtype :=
      fun x => ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩
    haveI : ∀ j, ((T j).comap (⊤ : Subgroup G).subtype).FiniteIndex := by
      intro j
      unfold T
      infer_instance
    have h := geometric_index_growth ⊤ H (fun x => ⟨1, H.one_mem, Subgroup.mem_top _⟩)
      hi T anti lim
    exact h.congr' (Eventually.of_forall fun j => Subgroup.index_comap_of_surjective (T j) surj)
  obtain ⟨j, v, pos, W, fg, ne, sec, fixedH, fixedKer⟩ :=
    (models H hc hi).positive op anti grow
  have gt := (sec.toSections.sections pos).general ((IntermediateField.fg_top_iff).mpr
    (IntermediateField.essFiniteType_iff.mpr fg))
  refine ⟨j, W, ne, gt, ?_⟩
  rintro g ⟨y, hy, e⟩ x hx
  have mem : y⁻¹ * g ∈ (π j).ker := by
    change π j (y⁻¹ * g) = 1
    rw [map_mul, map_inv, e, inv_mul_cancel]
  calc
    σ g x = σ (y * (y⁻¹ * g)) x := by rw [mul_inv_cancel_left]
    _ = σ y (σ (y⁻¹ * g) x) := by rw [map_mul]; rfl
    _ = x := by rw [fixedKer _ mem _ hx, fixedH _ hy _ hx]

end Q473Plus.Cad

