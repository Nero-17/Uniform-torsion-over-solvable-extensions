import CharRestrict39

namespace Q473Plus.Effect.RankTables

theorem character_full_proj39 {p r n k : ℕ} [Fact p.Prime]
    (π t' : Module.End ℤ_[p] (Fin r × Fin n → ℤ_[p]))
    (left : ∀ x, t' (π x) = (p : ℤ_[p])^k • x) (i : Fin n)
    (proj : ∀ a : Fin r → ZMod (p^k), ∃ v ∈ LinearMap.range t',
      ∀ j, PadicInt.toZModPow (p := p) k (v (j,i)) = a j) :
    ∀ a : Fin r → ℤ_[p], ∃ v ∈ LinearMap.range t', ∀ j, v (j,i) = a j := by
  intro a
  obtain ⟨v,hv,h⟩ := proj (fun j => PadicInt.toZModPow (p := p) k (a j))
  have hd : ∀ j, (p : ℤ_[p])^k ∣ a j - v (j,i) := by
    intro j
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero]
    exact (h j).symm
  choose b hb using hd
  let z : Fin r × Fin n → ℤ_[p] := fun q => b q.1
  refine ⟨v + (p : ℤ_[p])^k • z, (LinearMap.range t').add_mem hv ⟨π z, left z⟩, ?_⟩
  intro j
  change v (j,i) + (p : ℤ_[p])^k * b j = a j
  rw [← hb j, add_comm, sub_add_cancel]

#print axioms character_full_proj39
end Q473Plus.Effect.RankTables
