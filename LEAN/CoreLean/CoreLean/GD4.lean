module

public import CoreLean.GD3

@[expose] public section

/-! # `lem:g-walks`: attaching the factor `𝒢_□`

BALABAN_CORE.tex, proof of `lem:g-walks`, "the families of the parts" (l. 9971–9984): each of the products (G3)–(G11)
ends with the factor `𝒢_□` of the cube `□` of its local factors. Given a family `P` of `0`-forms whose terms carry a cube
`g_P(ι)`, with the expansions of its terms of one cube `q` to operators `P_q`, and the family of `𝒢_□` from sources
(`1`-forms) to `0`-forms, the products `P_ι𝒢_{g_P(ι)}` of the linked pairs form a family and are an expansion of
`Σ_q P_q𝒢_q`. This is `prod_diag` with two factors, the spaces `0`-forms, `0`-forms and `1`-forms at the three junctions
(`E2`), the first factor carrying the cube `g_P(ι)` and the second its own index.
* `E2`, `rest1CLM`, `kindE2`, `RstE2`, `I2`, `att2`, `attLoc`, `AttIdx`, `attW`, `attK`, `chainComp_two`, `attachG`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- The spaces at the junctions of `P·𝒢_□`: `0`-forms, `0`-forms, `1`-forms. -/
def E2 (S : SeqDom) (N : ℕ) : Fin 3 → Type := ![Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ,
  Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, Form1 N (SequenceAverages.N0 S)]

instance instE2NAG : (i : Fin 3) → NormedAddCommGroup (E2 S N i)
  | 0 => inferInstanceAs (NormedAddCommGroup (Fine → Mat))
  | 1 => inferInstanceAs (NormedAddCommGroup (Fine → Mat))
  | 2 => inferInstanceAs (NormedAddCommGroup Forms)

instance instE2NS : (i : Fin 3) → NormedSpace ℂ (E2 S N i)
  | 0 => inferInstanceAs (NormedSpace ℂ (Fine → Mat))
  | 1 => inferInstanceAs (NormedSpace ℂ (Fine → Mat))
  | 2 => inferInstanceAs (NormedSpace ℂ Forms)

instance instE2FD : (i : Fin 3) → FiniteDimensional ℂ (E2 S N i)
  | 0 => inferInstanceAs (FiniteDimensional ℂ (Fine → Mat))
  | 1 => inferInstanceAs (FiniteDimensional ℂ (Fine → Mat))
  | 2 => inferInstanceAs (FiniteDimensional ℂ Forms)

/-- **The restriction `1_X` of `1`-forms** as a continuous linear map. -/
def rest1CLM (S : SeqDom) (N : ℕ) (X : Set (Site (SequenceAverages.N0 S))) :
    Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f μ x => if x ∈ X then f μ x else 0
      map_add' := fun f g => by
        funext μ x
        by_cases hx : x ∈ X <;> simp [hx]
      map_smul' := fun c f => by
        funext μ x
        by_cases hx : x ∈ X <;> simp [hx] }

/-- The kinds at the junctions. -/
def kindE2 : (i : Fin 3) → ObjKind (N := N) (S := S) (E2 S N i)
  | 0 => sourceKind (N := N) (S := S)
  | 1 => sourceKind (N := N) (S := S)
  | 2 => sourceKind1 (N := N) (S := S)

/-- The restrictions at the junctions. -/
def RstE2 : (i : Fin 3) → Set Fine → E2 S N i →L[ℂ] E2 S N i
  | 0 => restCLM S N
  | 1 => restCLM S N
  | 2 => rest1CLM S N

/-- The index types of the two factors. -/
def I2 (IP Q : Type) : Fin 2 → Type := ![IP, Q]

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- The walks of the two factors of `attachG`. -/
def att2 {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q IP : Type} (ωP : IP → RWalk hD RW) (ωG : Q → RWalk hD RW) :
    (i : Fin 2) → I2 IP Q i → RWalk hD RW := fun i => match i with
  | 0 => ωP
  | 1 => ωG

/-- The cubes of the factors of `attachG`. -/
def attLoc {Q IP : Type} (gP : IP → Q) : (i : Fin 2) → I2 IP Q i → Option Q := fun i => match i with
  | 0 => fun x => some (gP x)
  | 1 => fun x => some x

/-- **The indices of `attachG`**: the linked pairs `(ι, q)` with `g_P(ι) = q`. -/
abbrev AttIdx {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q IP : Type} (ωP : IP → RWalk hD RW) (gP : IP → Q)
    (ωG : Q → RWalk hD RW) : Type :=
  DiagIdx (att2 ωP ωG) (attLoc gP) 1 (fun x => x)

/-- **The walks of `attachG`.** -/
abbrev attW {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q IP : Type} (ωP : IP → RWalk hD RW) (gP : IP → Q)
    (ωG : Q → RWalk hD RW) (ι : AttIdx ωP gP ωG) : RWalk hD RW :=
  tupleWalk (by norm_num) (fun i => att2 ωP ωG i (ι.1.1 i)) ι.1.2

/-- **The terms of `attachG`.** -/
abbrev attK {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q IP : Type} {ωP : IP → RWalk hD RW} {gP : IP → Q}
    {ωG : Q → RWalk hD RW} (KP : IP → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (KG : Q → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) :
    AttIdx ωP gP ωG → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
  fun ι Φ => (KP (ι.1.1 0) Φ).comp (KG (ι.1.1 1) Φ)

/-- **The composite of two factors without restrictions.** -/
lemma chainComp_two (K : ∀ i : Fin 2, E2 S N i.succ →L[ℂ] E2 S N i.castSucc) :
    chainComp 2 (E2 S N) (restA (RstE2 (S := S) (N := N)) fun _ => none) K = (K 0).comp (K 1) := by
  ext f x
  rfl

/-- **Attaching `𝒢_□`**: the products `P_ι𝒢_q` of the linked pairs with `g_P(ι) = q` form a family from sources to
`0`-forms with the constants of `lem:walk-calculus`(ii), `n = 2`, and are an expansion of `Σ_q P_q𝒢_q` wherever the terms
of `P` of the cube `q` are an expansion of `P_q`. -/
theorem attachG (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (h28 : 28 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ Sc : ℝ} (hδ : 0 < δ) (hSc : 0 ≤ Sc)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {Q IP : Type} [Fintype Q]
    {ωP : IP → RWalk hD RW} {bP : IP → ℝ} {KP : IP → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {BP : ℝ} {pP : ℤ}
    (hP : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 BP pP δ ωP bP KP) (gP : IP → Q)
    {ωG : Q → RWalk hD RW} {bG : Q → ℝ} {KG : Q → Quad S N → Forms →L[ℂ] (Fine → Mat)} {BG : ℝ} {pG : ℤ}
    (hG : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔 BG pG δ ωG bG KG)
    (hpG : |((pG : ℤ) : ℝ)| ≤ Sc) :
    let ω2 : (i : Fin 2) → I2 IP Q i → RWalk hD RW := att2 ωP ωG
    let loc2 : (i : Fin 2) → I2 IP Q i → Option Q := attLoc gP
    IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔
        ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc * countN2 S.L RW * (BP * BG)) (pP + pG) (δ / 2)
        (attW ωP gP ωG)
        (fun ι => (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc * (bP (ι.1.1 0) * bG (ι.1.1 1)))
        (attK KP KG) ∧
      ∀ (Φ : Quad S N) (Pop : Q → (Fine → Mat) →L[ℂ] (Fine → Mat)), Admissible hD RW 𝔔 Set.univ Φ →
        (∀ q, IsWalkExpansion (fun ι Φ => if gP ι = q then KP ι Φ else 0) Φ (Pop q)) →
        IsWalkExpansion (fun (ι : DiagIdx ω2 loc2 1 (fun x => x)) Φ => (KP (ι.1.1 0) Φ).comp (KG (ι.1.1 1) Φ)) Φ
          (∑ q, (Pop q).comp (KG q Φ)) := by
  intro ω2 loc2
  let b2 : (i : Fin 2) → I2 IP Q i → ℝ := fun i => match i with
    | 0 => bP
    | 1 => bG
  let K2 : (i : Fin 2) → I2 IP Q i → Quad S N → E2 S N i.succ →L[ℂ] E2 S N i.castSucc := fun i => match i with
    | 0 => KP
    | 1 => KG
  have hfam : ∀ i : Fin 2, IsWalkFamily G (kindE2 (S := S) (N := N) i.succ) (kindE2 i.castSucc) 𝔔 (![BP, BG] i)
      (![pP, pG] i) δ (ω2 i) (b2 i) (K2 i) := by
    intro i
    fin_cases i
    exacts [hP, hG]
  have hp : ∀ i : Fin 2, 1 ≤ i.1 →
      |((∑ j ∈ Finset.univ.filter (fun j : Fin 2 => i ≤ j), ![pP, pG] j : ℤ) : ℝ)| ≤ Sc := by
    intro i hi
    fin_cases i
    · simp at hi
    · have : (Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) ≤ j)) = {1} := by decide
      simp only [Fin.mk_one, this, Finset.sum_singleton]
      simpa using hpG
  have hRst : ∀ i X f, RstE2 (S := S) (N := N) i X f = (kindE2 i).rest X f := by
    intro i X f
    fin_cases i
    · exact restCLM_eq X f
    · exact restCLM_eq X f
    · rfl
  have hbn : ∀ i, (kindE2 (S := S) (N := N) i).IsBlockNorm := by
    intro i
    fin_cases i
    exacts [sourceKind_isBlockNorm, sourceKind_isBlockNorm, sourceKind1_isBlockNorm]
  have hact : ∀ i u, (kindE2 (S := S) (N := N) i).act u 0 = 0 := by
    intro i u
    fin_cases i
    · show (sourceKind (N := N) (S := S)).act u (0 : Fine → Mat) = 0
      funext x; simp [sourceKind, Ad]
    · show (sourceKind (N := N) (S := S)).act u (0 : Fine → Mat) = 0
      funext x; simp [sourceKind, Ad]
    · show (sourceKind1 (N := N) (S := S)).act u (0 : Forms) = 0
      funext μ x; simp [sourceKind1, Ad]
  obtain ⟨hF, -, hE⟩ := prod_diag G hD RW h28 hsep 2 le_rfl hδ hSc hr1 hlog (E := E2 S N) kindE2 RstE2 hRst
    hbn hact 𝔔 ![BP, BG] ![pP, pG] ω2 b2 K2 hfam hp loc2 1 (fun x => x) (fun _ => rfl) (fun _ _ => none)
    (fun _ _ h => absurd h (by simp))
  refine ⟨hF.recast ?_ ?_ (fun ι => ?_) (fun ι Φ => ?_), fun Φ Pop hΦ hPop => ?_⟩
  · simp [Fin.prod_univ_two]
  · simp [Fin.sum_univ_two]
  · simp [Fin.prod_univ_two, b2]
  · exact chainComp_two _
  · let Kop2 : Q → (i : Fin 2) → E2 S N i.succ →L[ℂ] E2 S N i.castSucc := fun q i => match i with
      | 0 => Pop q
      | 1 => KG q Φ
    have hKop : ∀ q (i : Fin 2), IsWalkExpansion (fun x Φ => if loc2 i x = none ∨ loc2 i x = some q then
        K2 i x Φ else 0) Φ (Kop2 q i) := by
      intro q i
      fin_cases i
      · intro f
        refine HasSum.congr_fun (hPop q f) fun x => ?_
        show (if some (gP x) = none ∨ some (gP x) = some q then KP x Φ else 0) f =
          (if gP x = q then KP x Φ else 0) f
        by_cases hx : gP x = q
        · rw [if_pos (Or.inr (by rw [hx])), if_pos hx]
        · rw [if_neg (by simp [hx]), if_neg hx]
      · intro f
        have e : (fun x : Q => (if (some x : Option Q) = none ∨ some x = some q then KG x Φ else 0) f) =
            fun x => if x = q then KG q Φ f else 0 := funext fun x => by
          by_cases hx : x = q
          · subst hx; simp
          · rw [if_neg (by simp [hx]), if_neg hx]
            rfl
        show HasSum (fun x : Q => (if (some x : Option Q) = none ∨ some x = some q then KG x Φ else 0) f) _
        rw [e]
        exact hasSum_ite_eq q _
    have h := hE Φ Kop2 hΦ hKop
    intro f
    have h' := h f
    rw [show (∑ q, chainComp 2 (E2 S N) (restA RstE2 fun _ => none) (Kop2 q)) = ∑ q, (Pop q).comp (KG q Φ) from
      Finset.sum_congr rfl fun q _ => chainComp_two _] at h'
    exact HasSum.congr_fun h' fun ι => rfl

end WalkFamilies
end CoreLean

end
