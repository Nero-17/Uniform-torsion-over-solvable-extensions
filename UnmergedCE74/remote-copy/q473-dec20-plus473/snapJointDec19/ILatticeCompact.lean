import ITatePadic

namespace Q473.ITateProd

theorem tower_surj {p : ℕ} [Fact p.Prime] {M I : Type*} [AddCommGroup M]
    [Module ℤ_[p] M] [Fintype I]
    (f : (I → ℤ_[p]) →ₗ[ℤ_[p]] tower ℤ_[p] p M)
    (h : ∀ x : tower ℤ_[p] p M, ∀ n : ℕ, ∃ c, (f c).val n = x.val n) :
    Function.Surjective f := by
  classical
  intro x
  let S (n : ℕ) := {c : I → ℤ_[p] | (f c).val n = x.val n}
  have hc (n : ℕ) : IsClosed (S n) := by
    let liftZ (z : I → ZMod (p ^ n)) : I → ℤ_[p] := fun i => ((z i).val : ℤ_[p])
    let T := {z : I → ZMod (p ^ n) // liftZ z ∈ S n}
    let translate (z : I → ZMod (p ^ n)) (b : I → ℤ_[p]) :=
      liftZ z + (p : ℤ_[p]) ^ n • b
    have he (z : I → ZMod (p ^ n)) (b : I → ℤ_[p]) :
        (f (translate z b)).val n = (f (liftZ z)).val n := by
      unfold translate
      rw [map_add, map_smul]
      change (f (liftZ z)).val n + (p : ℤ_[p]) ^ n • (f b).val n = _
      rw [killedLevel, add_zero]
    have hs : S n = ⋃ z : T, Set.range (translate z.val) := by
      ext c
      constructor
      · intro H
        let z : I → ZMod (p ^ n) := fun i => PadicInt.toZModPow n (c i)
        have hd (i : I) : (p : ℤ_[p]) ^ n ∣ c i - liftZ z i := by
          rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
            map_sub, sub_eq_zero]
          change PadicInt.toZModPow n (c i) = PadicInt.toZModPow n ((z i).val : ℤ_[p])
          rw [map_natCast, ZMod.natCast_zmod_val]
        choose b hb using hd
        have eq : translate z b = c := by
          funext i
          exact ((sub_eq_iff_eq_add'.mp (hb i))).symm
        have hz : liftZ z ∈ S n := by
          change (f (liftZ z)).val n = x.val n
          rw [← he z b, eq]
          exact H
        exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, b, eq⟩
      · intro H
        obtain ⟨z, b, rfl⟩ := Set.mem_iUnion.mp H
        exact (he z.val b).trans z.property
    rw [hs]
    apply isClosed_iUnion_of_finite
    intro z
    have htranslate : Continuous (translate z.val) := by
      unfold translate
      fun_prop
    exact (isCompact_range htranslate).isClosed
  have step (n : ℕ) : S (n+1) ⊆ S n := by
    intro c H
    change (f c).val (n+1) = x.val (n+1) at H
    change (f c).val n = x.val n
    rw [← (f c).property.2 n, ← x.property.2 n, H]
  obtain ⟨c, H⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S step (fun n => h x n) (hc 0).isCompact hc
  exact ⟨c, Subtype.ext (funext fun n => Set.mem_iInter.mp H n)⟩

end Q473.ITateProd
