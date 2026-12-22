import Q473Plus.Effect.RunCandidate
import Q473Plus.Effect.PatchReturn
namespace Q473Plus.Effect.Payload
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000
abbrev RequestTag (V : Type) := V × Coeff × EqPatch × Packet × ℤ
variable {V : Type} {T : Type*}

def requestPayload (b : RequestTag V) : Input × ℤ :=
  (request b.2.1 b.2.2.1 b.2.2.2.1,b.2.2.2.2)

def decodeRequest (v : V) (x : Input × ℤ) : Option (RequestTag V) :=
  match x.1.1.2 with
  | [(patch,p)] => if x.1.2 = (1,(1,2)) then some (v,x.1.1.1,patch,p,x.2) else none
  | _ => none

theorem decodeRequest_iff (v : V) (x : Input × ℤ) (b : RequestTag V) :
    decodeRequest v x = some b ↔ b.1 = v ∧ requestPayload b = x := by
  constructor
  · rcases x with ⟨⟨⟨field,ps⟩,args⟩,N⟩
    cases ps with
    | nil => simp [decodeRequest]
    | cons h t =>
      rcases h with ⟨patch,p⟩
      cases t with
      | cons => simp [decodeRequest]
      | nil =>
        by_cases he : args = (1,(1,2))
        · subst args
          intro h
          have eq : (v,field,patch,p,N) = b := Option.some.inj h
          subst b
          exact ⟨rfl,rfl⟩
        · simp [decodeRequest,he]
  · rintro ⟨rfl,rfl⟩
    rfl

def requestInput (gate : RequestTag V → Bool) (b : RequestTag V) : Option (Input × ℤ) :=
  if gate b then some (requestPayload b) else none

theorem requestInput_iff (gate : RequestTag V → Bool) (b : RequestTag V) (x : Input × ℤ) :
    requestInput gate b = some x ↔ gate b = true ∧ decodeRequest b.1 x = some b := by
  rw [decodeRequest_iff]
  cases h : gate b <;> simp [requestInput,h]

variable [Encodable V] (machine : Nat.Partrec.Code) (solver : Input × ℤ →. Cut)
    (hc : Implements machine solver) (gate : RequestTag V → Bool)
    (output : RequestTag V → Cut → Option T)
include hc in
theorem requestCandidate_exact (q : T) :
    (∃ k, runCandidate machine (requestInput gate) output k = some q) ↔
      ∃ b y, gate b = true ∧ y ∈ solver (requestPayload b) ∧ output b y = some q := by
  rw [runCandidate_exact machine solver hc]
  constructor
  · rintro ⟨b,x,y,h,hy,hq⟩
    obtain ⟨hg,hd⟩ := (requestInput_iff gate b x).mp h
    exact ⟨b,y,hg,by rw [((decodeRequest_iff _ _ _).mp hd).2]; exact hy,hq⟩
  · rintro ⟨b,y,hg,hy,hq⟩
    exact ⟨b,_,y,by simp [requestInput,hg],hy,hq⟩

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K I : Type} [Field K] [NumberField K] [DecidableEq K]
  [Fintype I] (π : X ⟶ Spec (CommRingCat.of K))
variable {S J : Type} [Field S] [Algebra K S] [Fintype J] [Encodable J]
  (A : J → Subalgebra K S) {l b c m n : ℕ}
  (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
  (i : J) (j : Spec (CommRingCat.of (A i)) ⟶ X) [IsOpenImmersion j]

include hc in
theorem patch_return_candidate (D : X.Modules) (g : X ⟶ projective I) (e : Fin m ≃ I)
    (applySolver : onEmptyPatch π D g solver)
    (ext : NormalizedExtension) (α : K) (field : Coeff) (hf : Represents field α)
    (x : Fin n → A i) (eqs : List (Atlas.Formula K (Fin n))) (rel : relations x eqs)
    (base : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (A i))))
    (full : Algebra.adjoin K (Set.range x) = ⊤)
    (p : Packet) (pair : realizesPair A H T α b c i x p.1)
    (P : ChartSystem j (posCoords A H i b c)) (Q : ChartSystem j (negCoords A H T i c))
    (laws : presentedEmpty π j D g e α x field (equations α hf.2 eqs) p P Q)
    (N : ℤ) (v : V)
    (accept : gate (v,field,equations α hf.2 eqs,p,N) = true) :

    ∃ out, returnLaw α (equations α hf.2 eqs) p N out ∧
      ∃ k, runCandidate machine (requestInput gate) (fun b y => some (b,y)) k =
        some ((v,field,equations α hf.2 eqs,p,N),out) := by
  obtain ⟨out,mem,law⟩ := patch_return π A H T i j D g e solver applySolver ext α field hf
    x eqs rel base full p pair P Q laws N
  refine ⟨out,law,?_⟩
  apply (requestCandidate_exact machine solver hc gate (fun b y => some (b,y)) _).mpr
  exact ⟨(v,field,equations α hf.2 eqs,p,N),out,accept,mem,rfl⟩
end
end Q473Plus.Effect.Payload
