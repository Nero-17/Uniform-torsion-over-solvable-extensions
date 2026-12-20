import AtlasSectionFrameRealize19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open KaehlerDifferential
variable {L R : Type} [Field L] [CommRing R] [Algebra L R] {b m n : ℕ}

theorem section_relation_coeff21 (J : Fin n → Fin b → R) (w : Fin b → R)
    (h : w ∈ Submodule.span R (Set.range J)) :
    ∃ a : Fin n → R, ∀ j, w j = ∑ t, a t * J t j := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    refine ⟨fun t => if t = i then 1 else 0,fun j => ?_⟩
    simp [ite_mul]
  | zero => exact ⟨fun _ => 0,fun j => by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a,ha⟩ := hu
    obtain ⟨d,hd⟩ := hv
    refine ⟨fun t => a t + d t,fun j => ?_⟩
    simp only [Pi.add_apply,ha j,hd j,add_mul,Finset.sum_add_distrib]
  | smul c u _ hu =>
    obtain ⟨a,ha⟩ := hu
    refine ⟨fun t => c * a t,fun j => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,ha j,Finset.mul_sum,mul_assoc]

theorem section_matrix_rows21 (x : Fin b → R) (f : Fin m → Fin b)
    (J : Fin n → Fin b → R)
    (base : Module.Basis (Fin m) R (KaehlerDifferential L R))
    (coord : ∀ k, base k = D L R (x (f k)))
    (relations : ∀ w : Fin b → R, (∑ j, w j • D L R (x j)) = 0 →
      w ∈ Submodule.span R (Set.range J)) :
    ∃ (B : Fin b → Fin n → R) (W : Fin b → Fin m → R), ∀ i j,
      (∑ t, B i t * J t j) + (∑ k, W i k * (if j=f k then 1 else 0)) =
        if j=i then 1 else 0 := by
  let W := fun i k => base.repr (D L R (x i)) k
  let w := fun (i j : Fin b) => (if j=i then (1:R) else 0) -
    ∑ k, W i k * (if j=f k then 1 else 0)
  have mem (i : Fin b) : w i ∈ Submodule.span R (Set.range J) := by
    apply relations
    have eq : (∑ k, W i k • D L R (x (f k))) = D L R (x i) := by
      simpa only [coord,W] using base.sum_repr (D L R (x i))
    simp only [w,sub_smul,Finset.sum_sub_distrib,Finset.sum_smul,mul_smul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp [ite_smul,← Finset.smul_sum,eq]
  choose B hB using fun i => section_relation_coeff21 J (w i) (mem i)
  refine ⟨B,W,fun i j => ?_⟩
  rw [← hB i j]
  exact sub_add_cancel _ _
#print axioms section_matrix_rows21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
