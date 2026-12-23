import Mathlib

namespace Q473.X574

open scoped commutatorElement
variable {n ℓ : ℕ} {G : Type*} [Group G]

abbrev V (n ℓ : ℕ) := (Fin n → ZMod ℓ) × (Fin n → ZMod ℓ)

def shear (i j : Fin n) (v : V n ℓ) : V n ℓ :=
  (fun t => v.1 t + if t = i then v.1 j else 0,
   fun t => v.2 t - if t = j then v.2 i else 0)

theorem relation (i j k : Fin n) (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (v : V n ℓ) :
    shear i k (shear k j v) = shear i j (shear k j (shear i k v)) := by
  apply Prod.ext <;> funext t <;>
    simp only [shear, if_pos rfl, if_neg ij, if_neg ij.symm, if_neg ki,
      if_neg ki.symm, if_neg kj, if_neg kj.symm] <;> split_ifs <;> ring

def Has (ρ : G →* Equiv.Perm (V n ℓ)) (U : Subgroup G) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∃ g ∈ U, ∀ v, ρ g v = shear i j v

theorem single {P : Type*} {K : P → Type*} [∀ p, Group (K p)]
    (f : G →* (∀ p, K p)) (onto : Function.Surjective f)
    (p q : P) (ne : q ≠ p) (U : Subgroup (K p))
    (act : K q →* Equiv.Perm (V n ℓ))
    (std : Has act ⊤) :
    Has (act.comp ((Pi.evalMonoidHom K q).comp f))
      (U.comap ((Pi.evalMonoidHom K p).comp f)) := by
  classical
  intro i j hij
  obtain ⟨a, _, ha⟩ := std i j hij
  obtain ⟨g, hg⟩ := onto (Pi.mulSingle q a)
  refine ⟨g, ?_, ?_⟩
  · change f g p ∈ U
    rw [hg, Pi.mulSingle_eq_of_ne ne.symm]
    exact U.one_mem
  · change ∀ v, act (f g q) v = shear i j v
    rw [hg, Pi.mulSingle_eq_same]
    exact ha

theorem layers (ρ : G →* Equiv.Perm (V n ℓ)) (hn : 2 < n)
    (U : ℕ → Subgroup G) (base : Has ρ (U 0))
    (step : ∀ d, ⁅U d, U d⁆ ≤ U (d+1)) (d : ℕ) : Has ρ (U d) := by
  induction d with
  | zero => exact base
  | succ d ih =>
    intro i j ij
    obtain ⟨k, ki, kj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
    obtain ⟨a, ha, ea⟩ := ih i k ki.symm
    obtain ⟨b, hb, eb⟩ := ih k j kj
    refine ⟨⁅a,b⁆, step d (Subgroup.commutator_mem_commutator ha hb), ?_⟩
    intro v
    obtain ⟨w, rfl⟩ := (ρ (b * a)).surjective v
    rw [← Equiv.Perm.mul_apply, ← map_mul, show ⁅a,b⁆ * (b * a) = a * b by
      rw [commutatorElement_def]; group]
    simp only [map_mul, Equiv.Perm.mul_apply, ea, eb]
    exact relation i j k ij ki kj w

theorem fixed {ρ : G →* Equiv.Perm (V n ℓ)} {U : Subgroup G}
    (hn : 2 < n) (h : Has ρ U) (v : V n ℓ)
    (hv : ∀ g ∈ U, ρ g v = v) : v = 0 := by
  have eq : ∀ i j : Fin n, i ≠ j → shear i j v = v := by
    intro i j hij
    obtain ⟨g, hg, e⟩ := h i j hij
    exact (e v).symm.trans (hv g hg)
  apply Prod.ext
  · funext j
    obtain ⟨i, hij, _⟩ := Fin.exists_ne_and_ne_of_two_lt j j hn
    have a := congrArg (fun w : V n ℓ => w.1 i) (eq i j hij)
    simpa [shear] using a
  · funext i
    obtain ⟨j, hji, _⟩ := Fin.exists_ne_and_ne_of_two_lt i i hn
    have a := congrArg (fun w : V n ℓ => w.2 j) (eq i j hji.symm)
    simpa [shear] using a

theorem primary {T : Type*} [AddCommGroup T]
    {ρ : G →* Equiv.Perm (V n ℓ)} {U : Subgroup G}
    (hn : 2 < n) (h : Has ρ U) (act : G → T →+ T)
    (coord : {x : T // ℓ • x = 0} ↪ V n ℓ)
    (zero : coord ⟨0, smul_zero _⟩ = 0)
    (equiv : ∀ g ∈ U, ∀ x hx,
      ρ g (coord ⟨x,hx⟩) = coord ⟨act g x, by rw [← map_nsmul, hx, map_zero]⟩)
    (k : ℕ) (x : T) (tors : ℓ ^ k • x = 0)
    (inv : ∀ g ∈ U, act g x = x) : x = 0 := by
  induction k generalizing x with
  | zero => simpa using tors
  | succ k ih =>
    have hx : ℓ • x = 0 := by
      apply ih
      · rw [← mul_smul, ← pow_succ]
        exact tors
      · intro g hg
        rw [map_nsmul, inv g hg]
    have hv : coord ⟨x,hx⟩ = 0 := by
      apply fixed hn h
      intro g hg
      rw [equiv g hg x hx]
      exact congrArg coord (Subtype.ext (inv g hg))
    exact congrArg Subtype.val (coord.injective (hv.trans zero.symm))

end Q473.X574

