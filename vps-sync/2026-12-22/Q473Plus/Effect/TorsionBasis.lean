import Mathlib
namespace Q473Plus.Effect.Atlas.Query
variable {H : Type*} [AddCommGroup H] {N m : ℕ} [NeZero N]

abbrev torsionPoints (N : ℕ) (H : Type*) [AddCommGroup H] : AddSubgroup H :=
  (nsmulAddMonoidHom (α := H) N).ker

omit [NeZero N] in
theorem reduce_nsmul {x : H} (hx : N • x = 0) (a : ℕ) : (a % N) • x = a • x := by
  calc
    _ = (a % N + N * (a / N)) • x := by
      rw [add_smul,mul_comm N,mul_smul,hx,smul_zero,add_zero]
    _ = _ := by rw [Nat.mod_add_div]

variable (N) (b : Fin m → H) (hb : ∀ i, N • b i = 0)

def torsionCoordinates (hb : ∀ i, N • b i = 0) : (Fin m → ZMod N) →+ torsionPoints N H where
  toFun c := ⟨∑ i, (c i).val • b i,by
    change N • (∑ i, (c i).val • b i) = 0
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_comm,hb i,smul_zero]⟩
  map_zero' := by
    apply Subtype.ext
    change (∑ i, ((0 : Fin m → ZMod N) i).val • b i) = 0
    simp
  map_add' c d := by
    apply Subtype.ext
    change (∑ i, (c i + d i).val • b i) =
      (∑ i, (c i).val • b i) + ∑ i, (d i).val • b i
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [ZMod.val_add,reduce_nsmul (hb i),add_smul]

theorem torsionCoordinates_single (i : Fin m) :
    (torsionCoordinates N b hb (Pi.single i 1)).val = b i := by
  change (∑ j, ((Pi.single i 1 : Fin m → ZMod N) j).val • b j) = b i
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same,ZMod.val_one_eq_one_mod,reduce_nsmul (hb i),one_smul]
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem torsionCoordinates_iff :
    Function.Bijective (torsionCoordinates N b hb) ↔
      Function.Injective (fun c : Fin m → ZMod N => ∑ i, (c i).val • b i) ∧
      ∀ x : H, N • x = 0 → ∃ c : Fin m → ZMod N, ∑ i, (c i).val • b i = x := by
  constructor
  · rintro ⟨hi,hs⟩
    refine ⟨fun _ _ h => hi (Subtype.ext h),?_⟩
    intro x hx
    obtain ⟨c,hc⟩ := hs ⟨x,hx⟩
    exact ⟨c,congrArg Subtype.val hc⟩
  · rintro ⟨hi,hs⟩
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h),?_⟩
    intro x
    obtain ⟨c,hc⟩ := hs x.val x.property
    exact ⟨c,Subtype.ext hc⟩

theorem torsionCoordinates_equiv_iff :
    Function.Bijective (torsionCoordinates N b hb) ↔
      ∃ e : (Fin m → ZMod N) ≃+ torsionPoints N H, ∀ i, (e (Pi.single i 1)).val = b i := by
  constructor
  · intro h
    exact ⟨AddEquiv.ofBijective (torsionCoordinates N b hb) h,torsionCoordinates_single N b hb⟩
  · rintro ⟨e,he⟩
    have eq (c : Fin m → ZMod N) : e c = torsionCoordinates N b hb c := by
      have exp : c = ∑ i, (c i).val • (Pi.single i 1 : Fin m → ZMod N) := by
        funext j
        rw [Finset.sum_apply,Finset.sum_eq_single j]
        · rw [Pi.smul_apply,Pi.single_eq_same,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
        · intro i _ h
          rw [Pi.smul_apply,Pi.single_eq_of_ne h.symm,smul_zero]
        · simp
      calc
        _ = e (∑ i, (c i).val • (Pi.single i 1 : Fin m → ZMod N)) := congrArg e exp
        _ = _ := by
          rw [map_sum]
          apply Subtype.ext
          change (torsionPoints N H).subtype _ = ∑ i, (c i).val • b i
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_nsmul,map_nsmul]
          exact congrArg (fun a => (c i).val • a) (he i)
    rw [← funext eq]
    exact e.bijective

include hb in
theorem torsionBasis_iff :
    (Function.Injective (fun c : Fin m → ZMod N => ∑ i, (c i).val • b i) ∧
      ∀ x : H, N • x = 0 → ∃ c : Fin m → ZMod N, ∑ i, (c i).val • b i = x) ↔
      ∃ e : (Fin m → ZMod N) ≃+ torsionPoints N H, ∀ i, (e (Pi.single i 1)).val = b i := by
  exact (torsionCoordinates_iff N b hb).symm.trans (torsionCoordinates_equiv_iff N b hb)
end Q473Plus.Effect.Atlas.Query
