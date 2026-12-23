import Mathlib

open scoped Pointwise

namespace Q473.Index558

theorem index (p : ℕ) [Fact p.Prime] {m : ℕ} (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Nat.card ((Fin m → ℤ_[p]) ⧸
      (Submodule.span ℤ_[p] {Pi.single a 1 + Pi.single c 1, Pi.single b 1} ⊔
        (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] (Fin m → ℤ_[p])))) = p ^ (m - 2) := by
  classical
  let u : Fin m → ℤ_[p] := Pi.single a 1 + Pi.single c 1
  let v : Fin m → ℤ_[p] := Pi.single b 1
  have ua : u a = 1 := by simp [u, Pi.single_apply, hac, hac.symm]
  have ub : u b = 0 := by simp [u, Pi.single_apply, hab, hab.symm, hbc, hbc.symm]
  have va : v a = 0 := by simp [v, Pi.single_apply, hab, hab.symm]
  have vb : v b = 1 := by simp [v]
  let I : Finset (Fin m) := ({a,b} : Finset (Fin m))ᶜ
  let r : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  letI : Module ℤ_[p] (ZMod p) := r.toModule
  let f : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] (↥I → ZMod p) :=
    { toFun := fun x i => r (x i - (x a * u i + x b * v i))
      map_add' := by
        intro x y
        funext i
        simp only [Pi.add_apply, ← map_add]
        congr 1
        ring
      map_smul' := by
        intro t x
        funext i
        change r (t * x i - (t * x a * u i + t * x b * v i)) =
          r t * r (x i - (x a * u i + x b * v i))
        rw [← map_mul]
        congr 1
        ring }
  have sur : Function.Surjective f := by
    intro y
    let x : Fin m → ℤ_[p] := fun i => if h : i ∈ I then ((y ⟨i,h⟩).val : ℤ_[p]) else 0
    have xa : x a = 0 := by simp [x, I]
    have xb : x b = 0 := by simp [x, I]
    refine ⟨x, ?_⟩
    funext i
    change r (x i - (x a * u i + x b * v i)) = y i
    rw [xa, xb]
    simp [x, i.property]
  have hker : LinearMap.ker f = Submodule.span ℤ_[p] {u,v} ⊔
      (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] (Fin m → ℤ_[p])) := by
    apply le_antisymm
    · intro x hx
      have hx' := LinearMap.mem_ker.mp hx
      let z := x a • u + x b • v
      have hd (i : Fin m) : (p : ℤ_[p]) ∣ (x - z) i := by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
          ← PadicInt.ker_toZMod, RingHom.mem_ker]
        by_cases h : i ∈ I
        · exact congrFun hx' ⟨i,h⟩
        · have hi : i = a ∨ i = b := by
            simpa only [I, Finset.mem_compl, not_not, Finset.mem_insert, Finset.mem_singleton] using h
          rcases hi with rfl | rfl <;> simp [z, ua, ub, va, vb]
      choose w hw using hd
      refine Submodule.mem_sup.mpr ⟨z, Submodule.mem_span_pair.mpr ⟨x a, x b, rfl⟩,
        x - z, ?_, by abel⟩
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨w, Submodule.mem_top, funext fun i => (hw i).symm⟩
    · apply sup_le
      · apply Submodule.span_le.mpr
        intro x hx
        rcases (show x = u ∨ x = v from hx) with hu | hv
        · subst x
          apply LinearMap.mem_ker.mpr
          funext i
          change r (u i - (u a * u i + u b * v i)) = 0
          simp [ua, ub]
        · subst x
          apply LinearMap.mem_ker.mpr
          funext i
          change r (v i - (v a * u i + v b * v i)) = 0
          simp [va, vb]
      · intro x hx
        obtain ⟨w, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
        apply LinearMap.mem_ker.mpr
        rw [map_smul]
        funext i
        change r (p : ℤ_[p]) * f w i = 0
        simp
  have hc : Fintype.card ↥I = m - 2 := by
    rw [Fintype.card_coe, show I = ({a,b} : Finset (Fin m))ᶜ from rfl, Finset.card_compl]
    simp [hab]
  change Nat.card ((Fin m → ℤ_[p]) ⧸ (Submodule.span ℤ_[p] {u,v} ⊔
    (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] (Fin m → ℤ_[p])))) = _
  rw [← hker, Nat.card_congr (f.quotKerEquivOfSurjective sur).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, hc]

end Q473.Index558
