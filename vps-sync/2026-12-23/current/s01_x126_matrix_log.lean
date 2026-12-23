import s01_x126_fixed_lift
import s08_2235_mercator_fixed

namespace Q473Plus.Exact.FactorOrder126
open Q473.Limit Q473.Main Q473.CE74.TowerPoint Matrix

variable {A G U : Type*} [AddCommGroup A] [Group G] [Group U] [TopologicalSpace U]

private theorem diff_dvd {p : ℕ} [Fact p.Prime] (k : ℕ) (x y : ℤ_[p])
    (h : PadicInt.toZModPow k x = PadicInt.toZModPow k y) :
    (p : ℤ_[p]) ^ k ∣ x - y := by
  rwa [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton] at h

noncomputable def reducedAction {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : U →* Matrix.GeneralLinearGroup (Fin n) ℤ_[p]) (k : ℕ)
    (a : U) (v : Fin n → ZMod (p ^ k)) :=
  (M a).val.map (PadicInt.toZModPow k) *ᵥ v

theorem matrix_log {p g : ℕ} [Fact p.Prime] (h : ℕ)
    (ρ : G → (A ≃+ A)) (P : AddSubgroup A)
    (fixed : ∀ x : P, fixedAt ρ h x.val)
    (e : Fin (2*g) → ℕ) (fac : Nonempty (P ≃+ (∀ j, ZMod (p ^ e j))))
    (j : Fin (2*g)) (hk : 0 < e j)
    (T : AddSubgroup A) (mem : ∀ z : A, z ∈ T ↔ p ^ e j • z = 0)
    (τ : G → (T ≃+ T)) (compat : ∀ σ (y : T), (τ σ y).val = ρ σ y.val)
    (f : G →* U) (hf : Function.Surjective f)
    (c : T ≃+ (Fin (2*g) → ZMod (p ^ e j)))
    (M : U →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    (closed : ∀ v, IsClosed {a : U | reducedAction M (e j) a v = v})
    (eqv : ∀ σ y, reducedAction M (e j) (f σ) (c y) = c (τ σ y)) :
    ∃ (x : P) (y : T) (v : ↥(padicLattice p (Fin (2*g)))),
      y.val = x.val ∧ addOrderOf x = p ^ e j ∧ addOrderOf x.val = p ^ e j ∧
      addOrderOf y = p ^ e j ∧ fixedAt τ h y ∧
      padicReduction p (Fin (2*g)) 1 v ≠ 0 ∧
      padicReduction p (Fin (2*g)) (e j) v = c y ∧
      let u := (padicLatticeEquiv p (Fin (2*g))).symm v
      ∀ a ∈ closure (Subgroup.derivedSeries U h : Set U),
        reducedAction M (e j) a (c y) = c y ∧
        (∃ w : Fin (2*g) → ℤ_[p], ((M a).val - 1) *ᵥ u = (p : ℤ_[p]) ^ (e j) • w) ∧
        ((M a).val.map (PadicInt.toZModPow 2) = 1 →
          ∃ L : Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[p],
            HasSum (fun n : ℕ => ((-1 : ℚ_[p]) ^ n / ((n+1 : ℕ) : ℚ_[p])) •
              (((M a).val - 1).map (algebraMap ℤ_[p] ℚ_[p])) ^ (n+1))
              (L.map (algebraMap ℤ_[p] ℚ_[p])) ∧
            ∀ i, (p : ℤ_[p]) ^ (e j) ∣ (L *ᵥ u) i) := by
  obtain ⟨x, y, v, hxy, hx, hx', hy, fy, prim, red, fixv⟩ :=
    fixed_lift h ρ P fixed e fac j hk T mem τ compat f hf c
      (reducedAction M (e j)) closed eqv
  refine ⟨x, y, v, hxy, hx, hx', hy, fy, prim, red, ?_⟩
  let u := (padicLatticeEquiv p (Fin (2*g))).symm v
  dsimp only
  intro a ha
  have hv := fixv a ha
  refine ⟨by rw [← red]; exact hv, ?_⟩
  have hd (i : Fin (2*g)) : (p : ℤ_[p]) ^ (e j) ∣ ((M a).val *ᵥ u) i - u i := by
    apply diff_dvd
    rw [RingHom.map_mulVec]
    exact congrFun hv i
  choose w hw using hd
  have diff : ((M a).val - 1) *ᵥ u = (p : ℤ_[p]) ^ (e j) • w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    funext i
    exact hw i
  refine ⟨⟨w, diff⟩, ?_⟩
  intro ha2
  have hd2 (i l : Fin (2*g)) : (p : ℤ_[p]) ^ 2 ∣
      (M a).val i l - (1 : Matrix (Fin (2*g)) (Fin (2*g)) ℤ_[p]) i l := by
    apply diff_dvd
    have hh := congrArg (fun B : Matrix (Fin (2*g)) (Fin (2*g)) (ZMod (p^2)) => B i l) ha2
    by_cases hil : i = l <;> simpa [Matrix.one_apply, hil] using hh
  choose Y hY using hd2
  have hg : (M a).val - 1 = (p : ℤ_[p]) ^ 2 • Matrix.of Y := by
    apply Matrix.ext
    intro i l
    exact hY i l
  obtain ⟨L, _, hs, _, huniq⟩ :=
    Q473.Mercator2235.mercator_fixed p (M a).val (Matrix.of Y) u w (e j) hg diff
  exact ⟨L, hs, (huniq L hs).2⟩

end Q473Plus.Exact.FactorOrder126
