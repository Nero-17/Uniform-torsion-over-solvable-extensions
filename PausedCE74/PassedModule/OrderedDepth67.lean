import LogErrors66
namespace Q473Plus.Lie.Grid.Model

theorem ordered_depth67 {G M R : Type*} [Group G] [AddCommGroup M] [CommRing R] [Module R M]
    (p : R) (a : ℕ) (H : Subgroup G) (ℓ : G → M) (h1 : ℓ 1 = 0)
    (pair : ∀ u ∈ H, ∀ v ∈ H, (∃ x, ℓ u = p^(2*a) • x) →
      (∃ y, ℓ v = p^(2*a) • y) → ∃ z, ℓ (u*v) - (ℓ u + ℓ v) = p^(4*a-1) • z)
    (w : List G) (hw : ∀ g ∈ w, g ∈ H ∧ ∃ x, ℓ g = p^(2*a) • x) :
    (∃ x, ℓ w.prod = p^(2*a) • x) ∧
    (∃ z, ℓ w.prod - (w.map ℓ).sum = p^(4*a-1) • z) := by
  have aux (t : List G) (ht : ∀ g ∈ t, g ∈ H ∧ ∃ x, ℓ g = p^(2*a) • x) :
      t.prod ∈ H ∧ (∃ x, ℓ t.prod = p^(2*a) • x) ∧
      (∃ z, ℓ t.prod - (t.map ℓ).sum = p^(4*a-1) • z) := by
    induction t with
    | nil => exact ⟨by simp, ⟨0, by simp [h1]⟩, ⟨0, by simp [h1]⟩⟩
    | cons g t ih =>
      obtain ⟨hg,hx⟩ := ht g (by simp)
      obtain ⟨hm,hy,⟨b,hb⟩⟩ := ih (fun u hu => ht u (List.mem_cons_of_mem _ hu))
      obtain ⟨z,hz⟩ := pair g hg t.prod hm hx hy
      obtain ⟨x,hx⟩ := hx
      obtain ⟨y,hy⟩ := hy
      simp only [List.prod_cons, List.map_cons, List.sum_cons]
      refine ⟨H.mul_mem hg hm, ?_, ⟨z+b, ?_⟩⟩
      · refine ⟨p^(4*a-1-2*a) • z + (x+y), ?_⟩
        rw [smul_add, smul_smul, ← pow_add, show 2*a+(4*a-1-2*a) = 4*a-1 by omega,
          smul_add, ← hx, ← hy, ← hz, sub_add_cancel]
      · rw [smul_add, ← hz, ← hb]
        abel
  exact (aux w hw).2

variable {p k : ℕ} [Fact p.Prime] {G : Type*} [Group G]
local notation "M" => Matrix (Fin k) (Fin k) ℤ_[p]
local notation "N" => Matrix (Fin k) (Fin k) ℚ_[p]

theorem ordered_intersection67 (ι : M →ₐ[ℤ_[p]] N) (L : Submodule ℚ_[p] N)
    (closed : ∀ x ∈ L, ∀ y ∈ L, x*y-y*x ∈ L)
    (H : Subgroup G) (ℓ : G → M) (logs : ∀ g ∈ H, ι (ℓ g) ∈ L)
    (a : ℕ) (h1 : ℓ 1 = 0)
    (pair : ∀ u ∈ H, ∀ v ∈ H, (∃ x, ℓ u = (p : ℤ_[p])^(2*a) • x) →
      (∃ y, ℓ v = (p : ℤ_[p])^(2*a) • y) →
      ∃ z, ℓ (u*v) - (ℓ u + ℓ v) = (p : ℤ_[p])^(4*a-1) • z)
    (w : List G) (hw : ∀ g ∈ w, g ∈ H ∧ ∃ x, ℓ g = (p : ℤ_[p])^(2*a) • x) :
    ∃ z ∈ (L.restrictScalars ℤ_[p]).comap ι.toLinearMap,
      ℓ w.prod - (w.map ℓ).sum = (p : ℤ_[p])^(4*a-1) • z := by
  have depth := (ordered_depth67 (p : ℤ_[p]) a H ℓ h1 pair w hw).2
  exact (log_errors66 ι L closed H ℓ logs 1 1 H.one_mem H.one_mem w
    (fun g hg => (hw g hg).1) (ℓ w.prod - (w.map ℓ).sum) (Or.inr rfl)).2.1 _ depth

end Q473Plus.Lie.Grid.Model
