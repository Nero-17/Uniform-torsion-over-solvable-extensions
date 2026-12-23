import s05_r1440_sat_reduce

noncomputable section
namespace Q473.CE74.SatReduce

variable (p : ℕ) (E : Type*) [AddCommGroup E]

theorem multiples_annihilate (u : E ⧸ multiples E p) : p • u = 0 := by
  obtain ⟨x, rfl⟩ := (multiples E p).mkQ_surjective u
  rw [← map_nsmul]
  change p • x ∈ LinearMap.ker (multiples E p).mkQ
  rw [Submodule.ker_mkQ]
  exact ⟨x, by simp⟩

instance multiplesModule : Module (ZMod p) (E ⧸ multiples E p) :=
  AddCommGroup.zmodModule (multiples_annihilate p E)

variable {E} (O : Submodule ℤ E)

def reduceMod : (O ⧸ multiples O p) →ₗ[ZMod p] (E ⧸ multiples E p) :=
  AddMonoidHom.toZModLinearMap p (reduce p O).toAddMonoidHom

def reduceDouble :
    ((O ⧸ multiples O p) × (O ⧸ multiples O p)) →ₗ[ZMod p]
      ((E ⧸ multiples E p) × (E ⧸ multiples E p)) :=
  (reduceMod p O).prodMap (reduceMod p O)

theorem sat_double (hp : p.Prime)
    (sat : ∀ (n : ℤ), n ≠ 0 → ∀ x : E, n • x ∈ O → x ∈ O)
    {i : ℕ} (b : Module.Basis (Fin (2 * i)) (ZMod p)
      ((O ⧸ multiples O p) × (O ⧸ multiples O p)))
    (Z : (E × E) →ₗ[ℤ] (E × E)) :
    LinearIndependent (ZMod p) (fun j => reduceDouble p O (b j)) ∧
    ∀ j, ∃ x y : O × O,
      let v : E × E := ((y.1 : E), (y.2 : E)) - Z ((x.1 : E), (x.2 : E))
      ((multiples E p).mkQ v.1, (multiples E p).mkQ v.2) =
        reduceDouble p O (b j) := by
  constructor
  · have hinj : Function.Injective (reduceDouble p O) := by
      intro a c hac
      change (reduce p O a.1, reduce p O a.2) = (reduce p O c.1, reduce p O c.2) at hac
      exact Prod.ext (reduce_injective p O hp sat (congrArg Prod.fst hac))
        (reduce_injective p O hp sat (congrArg Prod.snd hac))
    exact b.linearIndependent.map' (reduceDouble p O) (LinearMap.ker_eq_bot.mpr hinj)
  · intro j
    obtain ⟨u, hu⟩ := (multiples O p).mkQ_surjective (b j).1
    obtain ⟨w, hw⟩ := (multiples O p).mkQ_surjective (b j).2
    refine ⟨0, (u, w), ?_⟩
    change ((multiples E p).mkQ ((((u : E), (w : E)) - Z 0).1),
      (multiples E p).mkQ ((((u : E), (w : E)) - Z 0).2)) =
      (reduce p O (b j).1, reduce p O (b j).2)
    rw [map_zero, sub_zero, ← hu, ← hw, reduce_mk, reduce_mk]

end Q473.CE74.SatReduce
