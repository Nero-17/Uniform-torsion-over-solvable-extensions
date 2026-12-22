import Q473Plus.Effect.ImageFraction
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {U V : X.Opens}

theorem clear_on_affine (hu : IsAffineOpen U) (r : Γ(X,U))
    (eq : V = X.basicOpen r) (s : Γ(X,V)) :
    ∃ n : ℕ, ∀ d ≥ n, ∃ a : Γ(X,U),
      X.presheaf.map (homOfLE (show V ≤ U from eq ▸ X.basicOpen_le r)).op a =
        s * (X.presheaf.map (homOfLE (show V ≤ U from eq ▸ X.basicOpen_le r)).op r)^d := by
  let i := homOfLE (show V ≤ U from eq ▸ X.basicOpen_le r)
  letI := (X.presheaf.map i.op).hom.toAlgebra
  have := hu.isLocalization_of_eq_basicOpen r i eq
  obtain ⟨⟨a,⟨_,n,rfl⟩⟩,ha⟩ := IsLocalization.surj (Submonoid.powers r) s
  change s * X.presheaf.map i.op (r ^ n) = X.presheaf.map i.op a at ha
  rw [map_pow] at ha
  refine ⟨n, fun d hd => ⟨a * r^(d-n), ?_⟩⟩
  change X.presheaf.map i.op _ = s * (X.presheaf.map i.op r)^d
  rw [map_mul,map_pow,← ha,mul_assoc,← pow_add,Nat.add_sub_of_le hd]

theorem clear_cut (hu : IsAffineOpen U) (r : Γ(X,U))
    (eq : V = X.basicOpen r) (s : Γ(X,V)) :
    ∃ n : ℕ, ∀ d ≥ n, ∃ a : Γ(X,U),
      X.presheaf.map (homOfLE (show V ≤ U from eq ▸ X.basicOpen_le r)).op a =
        s * (X.presheaf.map (homOfLE (show V ≤ U from eq ▸ X.basicOpen_le r)).op r)^d ∧
      X.basicOpen a = X.basicOpen s := by
  obtain ⟨n,hn⟩ := clear_on_affine hu r eq s
  refine ⟨n+1,fun d hd => ?_⟩
  obtain ⟨a,ha⟩ := hn (d-1) (by omega)
  let i := homOfLE (show V ≤ U from eq ▸ X.basicOpen_le r)
  refine ⟨r*a,?_,?_⟩
  · rw [map_mul,ha,mul_left_comm,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)]
  · rw [Scheme.basicOpen_mul,← eq,← X.basicOpen_res a i.op,ha,Scheme.basicOpen_mul]
    have h : X.basicOpen (X.presheaf.map i.op r) = V := by
      rw [Scheme.basicOpen_res,← eq,inf_idem]
    by_cases he : d-1 = 0
    · rw [he,pow_zero,Scheme.basicOpen_one,inf_eq_left.mpr (X.basicOpen_le s)]
    · rw [Scheme.basicOpen_pow _ _ (Nat.pos_of_ne_zero he),h,inf_eq_left.mpr (X.basicOpen_le s)]
end
end Q473Plus.Effect.Payload
