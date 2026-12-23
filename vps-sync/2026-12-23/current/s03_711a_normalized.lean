import Q473Plus.Surface.Principal
import Q473Plus.Surface.Readout

namespace Q473Plus.Surface.Normal711
open Matrix QuadraticAlgebra
set_option maxHeartbeats 2400000

section
variable {R : Type*} [CommRing R]

def raw (D t c a b i j k l s : R) (z : Fin 4 → R) : Fin 4 → R :=
  ![(a-D*b*c)*i+t*(k+D*c*c*s), (a-D*b*c)*j+t*l,
    (b-a*c)*i+t*(k*c+c*s), (b-a*c)*j+t*(l*c)] + t^2 • z

theorem actual (D t c a b : R) (hn : a^2-D*b^2=1) (Y : Fin 4 → R) :
    Y ∈ surfaceProduct D t c a b 1 (-c) ↔
    ∃ i j k l s z, Y = raw D t c a b i j k l s z := by
  let Q : Submodule R (Fin 4 → R) :=
    { carrier := {y | ∃ i j k l s z, y = raw D t c a b i j k l s z}
      zero_mem' := by
        refine ⟨0,0,0,0,0,0,?_⟩
        funext n
        fin_cases n <;> simp [vecHead,vecTail,raw]
      add_mem' := by
        rintro _ _ ⟨i,j,k,l,s,z,rfl⟩ ⟨u,v,w,x,r,y,rfl⟩
        refine ⟨i+u,j+v,k+w,l+x,s+r,z+y,?_⟩
        funext n
        fin_cases n <;> simp [vecHead,vecTail,raw] <;> ring
      smul_mem' := by
        rintro r _ ⟨i,j,k,l,s,z,rfl⟩
        refine ⟨r*i,r*j,r*k,r*l,r*s,r • z,?_⟩
        funext n
        fin_cases n <;> simp [vecHead,vecTail,raw] <;> ring }
  constructor
  · have sub : surfaceProduct D t c a b 1 (-c) ≤ Q := by
      apply action_test
      · intro z
        refine ⟨0,0,0,0,0,z,?_⟩
        funext n
        fin_cases n <;> simp [vecHead,vecTail,raw]
      · intro i j
        refine ⟨i,j,0,0,0,0,?_⟩
        funext n
        fin_cases n <;> simp [vecHead,vecTail,raw,mulVec,dotProduct,Fin.sum_univ_four,linMat] <;> ring
      · intro k l s
        refine ⟨0,0,k,l,s,0,?_⟩
        rw [smul_mulVec]
        funext n
        fin_cases n <;> simp [vecHead,vecTail,raw,mulVec,dotProduct,Fin.sum_univ_four,semiMat] <;> ring
    exact fun h => sub h
  · rintro ⟨i,j,k,l,s,z,rfl⟩
    let P := surfaceProduct D t c a b 1 (-c)
    have semi : (t • semiMat D k 0 l (c*s)) *ᵥ ![1,0,-c,0] ∈ P :=
      Submodule.subset_span ⟨_,Submodule.subset_span (Or.inr ⟨k,0,l,s,rfl⟩),_,
        surfaceP_base D t 1 (-c),rfl⟩
    have H := P.add_mem (P.add_mem (linear_base D t c a b 1 (-c) i j) semi)
      (surface_floor D t c a b 1 (-c) hn z)
    rw [smul_mulVec] at H
    have hsemi : t • (semiMat D k 0 l (c*s) *ᵥ ![1,0,-c,0]) =
        ![t*(k+D*c*c*s), t*l, t*(k*c+c*s), t*(l*c)] := by
      funext n
      fin_cases n <;> simp [vecHead,vecTail,mulVec,dotProduct,Fin.sum_univ_four,semiMat] <;> ring
    rw [hsemi] at H
    convert H using 1
    funext n
    fin_cases n <;> simp [vecHead,vecTail,raw,mulVec,dotProduct,Fin.sum_univ_four,semiMat] <;> ring
end

variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}
local notation "A" => QuadraticAlgebra ℤ_[p] D 0

theorem normalized (X : (QuadraticAlgebra ℤ_[p] D 0)ˣ)
    (rel : (X.val : A) * ⟨1,-p⟩ = ⟨1,p⟩) (L h : ℕ) (Y : Fin 4 → ℤ_[p]) :
    let N : ℕ := 2^h
    let q := X.val ^ N
    let v : A := ⟨1,-p⟩
    let r : A := ↑(X ^ (1 - (N : ℤ)))
    let omegaGen : A := ⟨0,1⟩
    Y ∈ surfaceProduct D ((p : ℤ_[p])^L) p q.re q.im 1 (-p) ↔
      ∃ (i j k l s : ℤ_[p]) (z : Fin 4 → ℤ_[p]),
        (⟨Y 0,Y 2⟩ : A) = q*v * (i • (1 : A) + ((p : ℤ_[p])^L*k) • r +
          ((p : ℤ_[p])^(L+1)*s) • (omegaGen*r)) +
          (p : ℤ_[p])^(2*L) • (⟨z 0,z 2⟩ : A) ∧
        (⟨Y 1,Y 3⟩ : A) = q*v * (j • (1 : A) + ((p : ℤ_[p])^L*l) • r) +
          (p : ℤ_[p])^(2*L) • (⟨z 1,z 3⟩ : A) := by
  intro N q v r omegaGen
  have hv : IsUnit v.norm := by rw [unit_residue]; simp [v,QuadraticAlgebra.norm_def]
  have hrel : X.val * v = star v := by
    change X.val * (⟨1,-p⟩ : A) = _
    rw [rel]
    apply QuadraticAlgebra.ext <;> simp [v]
  have hx : X.val.norm = 1 := by
    have eq : (X.val * v).norm = (star v).norm := congrArg (fun y : A => y.norm) hrel
    rw [map_mul,QuadraticAlgebra.norm_star] at eq
    exact mul_right_cancel₀ hv.ne_zero (eq.trans (one_mul _).symm)
  have hq : q.re^2-D*q.im^2=1 := by
    have eq : q.norm = 1 := by rw [show q = X.val ^ N from rfl,map_pow,hx,one_pow]
    simpa [QuadraticAlgebra.norm_def,pow_two,mul_assoc] using eq
  have hr : q * r = X.val := by
    have eq : X ^ N * X ^ (1 - (N : ℤ)) = X := by
      rw [← zpow_natCast, ← _root_.zpow_add, show (N : ℤ) + (1 - (N : ℤ)) = 1 by ring,
        zpow_one]
    simpa [q,r] using congrArg (fun u : (QuadraticAlgebra ℤ_[p] D 0)ˣ => u.val) eq
  have hs : q*v*r = (⟨1,p⟩ : A) := by
    rw [mul_right_comm q v r,hr]
    exact rel
  have hw : q*v*(omegaGen*r) = omegaGen*(⟨1,p⟩ : A) := by rw [mul_left_comm,hs]
  rw [actual _ _ _ _ _ hq]
  refine exists_congr fun i => exists_congr fun j => exists_congr fun k =>
    exists_congr fun l => exists_congr fun s => exists_congr fun z => ?_
  simp only [mul_add, mul_smul_comm, mul_one, hs, hw]
  constructor
  · intro e
    subst Y
    constructor <;> apply QuadraticAlgebra.ext <;>
      simp [vecHead,vecTail,raw,v,omegaGen,pow_succ,show 2*L=L*2 by omega,pow_mul] <;> ring
  · rintro ⟨e,f⟩
    have e0 := congrArg (fun a : A => a.re) e
    have e2 := congrArg (fun a : A => a.im) e
    have e1 := congrArg (fun a : A => a.re) f
    have e3 := congrArg (fun a : A => a.im) f
    simp [v,omegaGen,pow_succ,show 2*L=L*2 by omega,pow_mul] at e0 e1 e2 e3
    funext n
    fin_cases n <;> simp [vecHead,vecTail,raw,e0,e1,e2,e3] <;> ring

end Q473Plus.Surface.Normal711
