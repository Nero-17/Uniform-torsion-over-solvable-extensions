import Q473Plus.Lie.ApproxRankSpan
import Q473Plus.Lie.NearbyForbid
namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model
set_option maxHeartbeats 1200000 in
theorem approx_rank_local {p d a b n : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L]
    (O : LocalIntegers p L) (S : Set (Mat d p)) (s : SplitFrame O S a) (hn : a+b < n)
    (X : Matrix (Fin d) (Fin d) O.V)
    (mem : X.map (@algebraMap O.V L _ _ O.incl) ∈ Submodule.span L (Set.range (fun t : S =>
      (t.val.map (algebraMap ℤ_[p] O.V)).map (@algebraMap O.V L _ _ O.incl))))
    (entry : ∃ i j, IsUnit (X i j)) (w u : Fin d → O.V)
    (approx : ∀ i j, (p : O.V)^(n-b) ∣ X i j - w i * u j) : False := by
  let := s.ring
  let := s.dom
  let := s.vr
  let := s.field
  let := s.base
  let := s.frac
  let : Algebra O.V L := O.incl
  let : IsFractionRing O.V L := O.frac
  let : Module.Finite ℤ_[p] O.V := Module.Finite.of_basis O.basis
  let f := (algebraMap s.V s.F).comp s.φ
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra ne
    obtain ⟨r,hr,hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ_[p]) x).exists_ne_zero_dvd
      (mem_nonZeroDivisors_of_ne_zero ne)
    have eq := map_dvd f hd
    rw [hx,zero_dvd_iff] at eq
    nth_rw 1 [PadicInt.unitCoeff_spec hr] at eq
    rw [map_mul,map_pow,map_natCast,map_mul,map_pow,map_natCast] at eq
    have pn : (p : s.F) ≠ 0 := by
      simpa using (map_ne_zero_iff (algebraMap s.V s.F) (IsFractionRing.injective s.V s.F)).mpr s.hp
    exact (mul_ne_zero (((PadicInt.unitCoeff hr).isUnit.map (algebraMap ℤ_[p] O.V)).map f).ne_zero
      (pow_ne_zero _ pn)) eq
  let g : L →+* s.F := IsFractionRing.lift inj
  have compat (x : O.V) : g ((@algebraMap O.V L _ _ O.incl) x) = f x := IsFractionRing.lift_algebraMap inj _
  refine approx_rank_span _ _ a b n s.hp s.nonunit hn s.div s.P s.Q s.inv s.integral s.denominator
    _ s.rep (X.map s.φ) ?_ ?_ (fun i => s.φ (w i)) (fun i => s.φ (u i)) ?_
  · have hmap (Y : Matrix (Fin d) (Fin d) O.V) :
        g.mapMatrix (Y.map (@algebraMap O.V L _ _ O.incl)) = (Y.map s.φ).map (algebraMap s.V s.F) := by
      ext i j
      exact compat _
    rw [← hmap]
    generalize X.map (@algebraMap O.V L _ _ O.incl) = Z at mem ⊢
    induction mem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t,rfl⟩ := hy
      rw [hmap]
      exact Submodule.subset_span ⟨t,rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul c y _ hy =>
      have e : g.mapMatrix (c • y) = g c • g.mapMatrix y := by
        ext i j
        exact map_mul g _ _
      rw [e]
      exact Submodule.smul_mem _ _ hy
  · obtain ⟨i,j,h⟩ := entry
    exact ⟨i,j,h.map s.φ⟩
  · intro i j
    simpa only [map_sub,map_mul,map_pow,map_natCast,Matrix.map_apply] using map_dvd s.φ (approx i j)
end Q473Plus.Lie.Nearby
