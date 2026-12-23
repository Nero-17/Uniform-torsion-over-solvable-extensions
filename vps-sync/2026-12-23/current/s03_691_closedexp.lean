import Q473Plus.Exact.SurfaceFromFree
import Q473Plus.Surface.BracketSmall
import Q473Plus.Surface.BracketDepth
import Q473Plus.Surface.OperatorSmall

namespace Q473Plus.Surface
open Q473Plus.Exact NormedSpace Matrix Q473Plus.Cad Q473Plus.Lie Filter Topology
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 2400000 in
theorem closedexp691 (_hp : 5 ≤ p) (ref : FreeLieReferences p)
    (D v w : ℤ_[p]) (L : ℕ) (hL : 2 ≤ L) (a b : ℕ → ℤ_[p])
    (hb : ∀ h, (p : ℤ_[p]) ∣ b h)
    (step : ∀ h, bracketSpan (matBracket ℤ_[p])
      (surfaceF D ((p : ℤ_[p])^L) p (a h) (b h)) =
      surfaceF D ((p : ℤ_[p])^L) p (a (h+1)) (b (h+1)))
    (E : (Fin 4 → ℤ_[p]) ≃ₗ[ℤ_[p]] surfaceP D ((p : ℤ_[p])^L) v w) :
    ∀ᶠ r : ℕ in atTop, 4*L+12 ≤ r ∧
      ∃ B : ℕ → Subgroup (SurfaceEnd p)ˣ, ∀ h : ℕ,
        let M := scaledF D ((p : ℤ_[p])^L) p (a h) (b h) p (r*2^h)
        IsClosed (B h : Set (SurfaceEnd p)ˣ) ∧
        (∀ g : (SurfaceEnd p)ˣ, g ∈ B h ↔
          ∃ x ∈ M.map (rationalOperator p), exp x = g.val) ∧
        (⁅B h,B h⁆ : Subgroup (SurfaceEnd p)ˣ).topologicalClosure = B (h+1) ∧
        (∀ T ∈ M, ∀ X : Fin 4 → ℤ_[p], ∃ Y : Fin 4 → ℤ_[p],
          (p : ℤ_[p])^2 • (E Y).val = T *ᵥ (E X).val) ∧
        bracketSpan (matBracket ℤ_[p]) M ≤ M.map ((p : ℤ_[p])^12 • LinearMap.id) := by
  letI := surface_continuous_smul p
  letI := surface_torsion_free p
  letI := surface_totally_disconnected p
  obtain ⟨I,J,hr,P,nb,small,left,series,comm⟩ := surface_from_free_lie ref
  filter_upwards [eventually_ge_atTop (4*L+12), op_small P nb] with r large bound
  have hc : (p : ℤ_[p]) ∣ (p : ℤ_[p])^L := dvd_pow_self _ (by omega)
  have le := bound D ((p : ℤ_[p])^L) p (a 0) (b 0)
  obtain ⟨U,closed,mem,inc,image⟩ := surface_exp_layers hr (opBracket p) opBracket_jacobi
    P small left series comm D p (a 0) (b 0) L r hc (hb 0) (by omega)
    (rationalOperator p) opBracket_integral le
  have recover (g : (SurfaceEnd p)ˣ) (hg : g ∈ U) :
      exp (matrixLog hr g.val) = g.val := by
    obtain ⟨x,hx,he⟩ := (mem g).mp hg
    rw [← he, left x (le hx)]
  have layers (h : ℕ) :
      layer (matBracket ℤ_[p]) (scaledF D ((p : ℤ_[p])^L) p (a 0) (b 0) p r) h =
        scaledF D ((p : ℤ_[p])^L) p (a h) (b h) p (r*2^h) := by
    induction h with
    | zero => simp [layer]
    | succ h ih =>
      change bracketSpan (matBracket ℤ_[p])
        (layer (matBracket ℤ_[p]) (scaledF D ((p : ℤ_[p])^L) p (a 0) (b 0) p r) h) = _
      rw [ih, pow_succ (2 : ℕ) h, ← Nat.mul_assoc, Nat.mul_two]
      unfold scaledF
      rw [bracketMap (matBracket ℤ_[p]) _ _
        ((p : ℤ_[p])^(r*2^h+r*2^h) • LinearMap.id), step h]
      intro X Y
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_smul, pow_add]
  refine ⟨large, closedLayer U, ?_⟩
  intro h
  have hj : 4*L+12 ≤ r*2^h :=
    large.trans (by simpa using Nat.mul_le_mul_left r (show 1 ≤ (2:ℕ)^h from Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) h)))
  refine ⟨?_, ?_, ?_, ?_, scaled_surface_depth D p (a h) (b h) (p : ℤ_[p])
    L (r*2^h) 12 hc (hb h) (by omega)⟩
  · cases h with
    | zero => exact closed
    | succ n =>
      rw [closedLayer]
      exact Subgroup.isClosed_topologicalClosure _
  · intro g
    have eq := image h
    rw [layers h] at eq
    constructor
    · intro hg
      refine ⟨matrixLog hr g.val, ?_, recover g (inc h hg)⟩
      exact eq.le ⟨g,hg,rfl⟩
    · rintro ⟨x,hx,ex⟩
      obtain ⟨t,ht,et⟩ := eq.ge hx
      change matrixLog hr t.val = x at et
      have tg : t = g := Units.ext ((recover t (inc h ht)).symm.trans
        ((congrArg exp et).trans ex))
      exact tg ▸ ht
  · rfl
  · intro T hT X
    obtain ⟨y,hy,ey⟩ := scaled_surface_small D p (a h) (b h) (p : ℤ_[p]) v w
      L (r*2^h) 2 (by omega) hT (E X).val
    refine ⟨E.symm ⟨y,hy⟩, ?_⟩
    rw [E.apply_symm_apply]
    exact ey

end Q473Plus.Surface
