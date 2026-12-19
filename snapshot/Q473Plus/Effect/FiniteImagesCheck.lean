import Q473Plus.SummandImage
namespace Q473Plus
variable {p : ℕ} [Fact p.Prime] {N M : Type} [Fintype N] [DecidableEq N]
  [Fintype M] [DecidableEq M]
local notation "Small" => Matrix.GeneralLinearGroup N ℤ_[p]
local notation "Large" => Matrix.GeneralLinearGroup M ℤ_[p]

theorem finite_summand_images_all {I : Type*} (H : I → Subgroup Small)
    (S : Set (Subgroup Large)) (fin : S.Finite)
    (spl : ∀ i, ∃ G ∈ S, Nonempty (ImageSummand (H i) G)) :
    ∃ T : Set (Subgroup Small), T.Finite ∧ ∀ i, ∃ a : Small,
      (H i).map (MulAut.conj a).toMonoidHom ∈ T := by
  classical
  letI : Fintype S := fin.fintype
  choose G mem hs using spl
  let s (i : I) := (hs i).some
  let code (i : I) : S × Matrix N M (ZMod p) :=
    (⟨G i, mem i⟩, (s i).proj.map PadicInt.toZMod)
  let rep (c : Set.range code) := c.property.choose
  refine ⟨Set.range (fun c => H (rep c)), Set.finite_range _, ?_⟩
  intro i
  let c : Set.range code := ⟨code i, i, rfl⟩
  have eq : code i = code (rep c) := c.property.choose_spec.symm
  have transfer {A B : Subgroup Large} (h : A = B)
      {U V : Subgroup Small} (x : ImageSummand U A) (y : ImageSummand V B)
      (same : x.proj.map PadicInt.toZMod = y.proj.map PadicInt.toZMod) :
      ∃ a : Small, U.map (MulAut.conj a).toMonoidHom = V := by
    subst B
    obtain ⟨a,e,he⟩ := summand_conjugacy x y same
    have act (z : U) : (MulAut.conj a).toMonoidHom z.val = (e z).val := by
      change a * z.val * a⁻¹ = _
      rw [he, mul_inv_cancel_right]
    refine ⟨a, ?_⟩
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact (act ⟨w,hw⟩).symm ▸ (e ⟨w,hw⟩).property
    · intro hz
      obtain ⟨w,hw⟩ := e.surjective ⟨z,hz⟩
      exact ⟨w.val,w.property,(act w).trans (congrArg Subtype.val hw)⟩
  obtain ⟨a,ha⟩ := transfer (congrArg (fun t => t.1.val) eq) (s i) (s (rep c))
    (congrArg Prod.snd eq)
  exact ⟨a,c,ha.symm⟩
end Q473Plus
