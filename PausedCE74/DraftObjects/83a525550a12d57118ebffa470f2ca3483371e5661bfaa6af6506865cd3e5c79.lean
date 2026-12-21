import K12

namespace Q473Plus.Audit.L12
open Filter Topology
open scoped BigOperators
noncomputable section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def cosetRep {m : ℕ} (H : Subgroup G) (e : (G ⧸ H) ≃ Fin m) :
    G →* Equiv.Perm (Fin m) where
  toFun g := e.symm.trans ((MulAction.toPerm g).trans e)
  map_one' := by ext j; simp
  map_mul' g h := by ext j; simp [mul_smul]

theorem continuous_cosetRep {m : ℕ} [TopologicalSpace (Equiv.Perm (Fin m))]
    (H : Subgroup G) (ho : IsOpen (H : Set G)) (e : (G ⧸ H) ≃ Fin m) :
    Continuous (cosetRep H e) := by
  apply continuous_iff_continuousAt.2
  intro g
  have h : ∀ j : Fin m, ∀ᶠ x in 𝓝 g, cosetRep H e x j = cosetRep H e g j := by
    intro j
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (e.symm j)
    have hc : Continuous (fun x : G => (g * a)⁻¹ * (x * a)) :=
      continuous_const.mul (continuous_id.mul continuous_const)
    have hn : ∀ᶠ x in 𝓝 g, (g * a)⁻¹ * (x * a) ∈ H :=
      hc.continuousAt.eventually (ho.mem_nhds (by simp))
    filter_upwards [hn] with x hx
    change e (x • e.symm j) = e (g • e.symm j)
    rw [← ha]
    apply congrArg e
    symm
    exact QuotientGroup.eq.mpr hx
  have he : cosetRep H e =ᶠ[𝓝 g] (fun _ => cosetRep H e g) := by
    filter_upwards [eventually_all.2 h] with x hx
    exact Equiv.ext hx
  exact continuousAt_const.congr_of_eventuallyEq he.symm

def layer (G : Type*) [Group G] [TopologicalSpace G] (m : ℕ) : Set (Subgroup G) :=
  {H | IsOpen (H : Set G) ∧ H.index = m}

theorem layer_bound {r : ℕ} (s : Fin r → G)
    (hd : Dense (Subgroup.closure (Set.range s) : Set G)) (m : ℕ) :
    (layer G (m+1)).Finite ∧ Nat.card (layer G (m+1)) ≤ (m.succ.factorial)^r := by
  classical
  letI : TopologicalSpace (Equiv.Perm (Fin (m+1))) := ⊥
  letI : DiscreteTopology (Equiv.Perm (Fin (m+1))) := ⟨rfl⟩
  have label : ∀ i : layer G (m+1), ∃ e : (G ⧸ i.val) ≃ Fin (m+1),
      e (QuotientGroup.mk (1 : G)) = 0 := by
    intro i
    have hc : Nat.card (G ⧸ i.val) = m+1 := i.property.2
    letI : Finite (G ⧸ i.val) := by
      exact Nat.finite_of_card_ne_zero (by rw [hc]; simp)
    letI := Fintype.ofFinite (G ⧸ i.val)
    let f := Fintype.equivFinOfCardEq (show Fintype.card (G ⧸ i.val) = m+1 by
      rw [← Nat.card_eq_fintype_card]; exact hc)
    exact ⟨f.trans (Equiv.swap (f (QuotientGroup.mk (1 : G))) 0), by simp⟩
  choose e he using label
  refine K12.factorial_bound s hd _ 0 (fun i => cosetRep i.val (e i))
    (fun i => continuous_cosetRep i.val i.property.1 (e i)) ?_
  intro i x
  change x ∈ i.val ↔ e i (x • (e i).symm 0) = 0
  rw [← he i, Equiv.symm_apply_apply, (e i).injective.eq_iff]
  change x ∈ i.val ↔ (QuotientGroup.mk (x * 1) : G ⧸ i.val) = QuotientGroup.mk 1
  rw [eq_comm, QuotientGroup.eq]
  simp

theorem bounded_sum {r : ℕ} (s : Fin r → G)
    (hd : Dense (Subgroup.closure (Set.range s) : Set G)) (B : ℕ) :
    let S := {H : Subgroup G | IsOpen (H : Set G) ∧ 0 < H.index ∧ H.index ≤ B}
    S.Finite ∧ Nat.card S ≤ ∑ j : Fin B, (j.val.succ.factorial)^r := by
  classical
  intro S
  letI : ∀ j : Fin B, Fintype (layer G (j.val+1)) :=
    fun j => (layer_bound s hd j.val).1.fintype
  let f : S → Σ j : Fin B, layer G (j.val+1) :=
    fun i => ⟨⟨i.val.index-1, by have := i.property.2; omega⟩,
      i.val, i.property.1, by dsimp; have := i.property.2; omega⟩
  have hi : Function.Injective f := by
    intro i k h
    exact Subtype.ext (congrArg (fun z : Σ j : Fin B, layer G (j.val+1) => z.2.val) h)
  letI : Finite S := Finite.of_injective f hi
  letI : Fintype S := Fintype.ofFinite S
  refine ⟨Set.toFinite S, ?_⟩
  rw [Nat.card_eq_fintype_card]
  refine (Fintype.card_le_of_injective f hi).trans ?_
  rw [Fintype.card_sigma]
  exact Finset.sum_le_sum (fun j _ => by
    rw [← Nat.card_eq_fintype_card]
    exact (layer_bound s hd j.val).2)

end
end Q473Plus.Audit.L12

