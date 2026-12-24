module

public import CoreLean.GridDG38
public import CoreLean.SecondEntry9

@[expose] public section

/-! # `lem:second-entry`, SE10: the diagonal products, the tuples, and the family of `R_C`

The closure of `UOnly'` under the constructions of the families of `G` and of the block inverse: the diagonal products
of tuples of families (`pdgK0`, with the restrictions of the cube of one factor), the attachment of the factor of one
cube (`attK`, `pdgK`), the tuples of families over `Fin n` (`tup2`, `tup4`, `tup5`, `tup6`), and the family of `R_C`
(`rcOp`). The tactic `uonly` is extended by them (`uonly2`).
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- **The diagonal products** of families reading the configuration only. -/
lemma UOnly'.pdgK0 {n : ℕ} {I : Fin n → Type} {ω : ∀ i, I i → RWalk hD RW} {Q : Type} {loc : ∀ i, I i → Option Q}
    {i₀ : Fin n} {g : I i₀ → Q} (Yq : Q → Fin (n + 1) → Option (Set (Bp S)))
    {K : ∀ i, I i → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} (hK : ∀ i, UOnly' (K i)) :
    UOnly' (pdgK0 (ω := ω) (loc := loc) (i₀ := i₀) (g := g) Yq K) := by
  intro ι Φ Φ' hU
  have e : (fun i => K i (ι.1.1 i) Φ') = (fun i => K i (ι.1.1 i) Φ) := funext fun i => hK i _ Φ Φ' hU
  show chainComp n (fun _ => Fine → Mat) (restA (fun _ => restCLM S N) (Yq (g (ι.1.1 i₀)))) (fun i => K i (ι.1.1 i) Φ') =
    chainComp n (fun _ => Fine → Mat) (restA (fun _ => restCLM S N) (Yq (g (ι.1.1 i₀)))) (fun i => K i (ι.1.1 i) Φ)
  rw [e]

/-- **The attachment of the factor of one cube.** -/
lemma UOnly'.attK {Q IP : Type} {ωP : IP → RWalk hD RW} {gP : IP → Q} {ωG : Q → RWalk hD RW}
    {KP : IP → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {KG : Q → Quad S N → Forms →L[ℂ] (Fine → Mat)}
    (hP : UOnly' KP) (hG : UOnly' KG) : UOnly' (attK (ωP := ωP) (gP := gP) (ωG := ωG) KP KG) := by
  intro ι Φ Φ' hU
  have e1 : KP (ι.1.1 0) Φ' = KP (ι.1.1 0) Φ := hP _ Φ Φ' hU
  have e2 : KG (ι.1.1 1) Φ' = KG (ι.1.1 1) Φ := hG _ Φ Φ' hU
  show (KP (ι.1.1 0) Φ').comp (KG (ι.1.1 1) Φ') = (KP (ι.1.1 0) Φ).comp (KG (ι.1.1 1) Φ)
  rw [e1, e2]

/-- **The diagonal products with the factor of one cube attached.** -/
lemma UOnly'.pdgK {n : ℕ} {hn : 1 ≤ n} {I : Fin n → Type} {ω : ∀ i, I i → RWalk hD RW} {Q : Type}
    {loc : ∀ i, I i → Option Q} {i₀ : Fin n} {g : I i₀ → Q} {ωZ : Q → RWalk hD RW}
    (Yq : Q → Fin (n + 1) → Option (Set (Bp S))) {K : ∀ i, I i → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)}
    {KZ : Q → Quad S N → Forms →L[ℂ] (Fine → Mat)} (hK : ∀ i, UOnly' (K i)) (hZ : UOnly' KZ) :
    UOnly' (pdgK (hn := hn) (ω := ω) (loc := loc) (i₀ := i₀) (g := g) (ωZ := ωZ) Yq K KZ) :=
  UOnly'.attK (UOnly'.pdgK0 Yq hK) hZ

section Tuples

variable {β : Type*}

lemma UOnly'.tup2 {I0 I1 : Type} {K0 : I0 → Quad S N → β} {K1 : I1 → Quad S N → β} (h0 : UOnly' K0)
    (h1 : UOnly' K1) : ∀ i, UOnly' (tup2 K0 K1 i) := by
  intro i
  fin_cases i
  exacts [h0, h1]

lemma UOnly'.tup4 {I0 I1 I2 I3 : Type} {K0 : I0 → Quad S N → β} {K1 : I1 → Quad S N → β} {K2 : I2 → Quad S N → β}
    {K3 : I3 → Quad S N → β} (h0 : UOnly' K0) (h1 : UOnly' K1) (h2 : UOnly' K2) (h3 : UOnly' K3) :
    ∀ i, UOnly' (tup4 K0 K1 K2 K3 i) := by
  intro i
  fin_cases i
  exacts [h0, h1, h2, h3]

lemma UOnly'.tup5 {I0 I1 I2 I3 I4 : Type} {K0 : I0 → Quad S N → β} {K1 : I1 → Quad S N → β}
    {K2 : I2 → Quad S N → β} {K3 : I3 → Quad S N → β} {K4 : I4 → Quad S N → β} (h0 : UOnly' K0) (h1 : UOnly' K1)
    (h2 : UOnly' K2) (h3 : UOnly' K3) (h4 : UOnly' K4) : ∀ i, UOnly' (tup5 K0 K1 K2 K3 K4 i) := by
  intro i
  fin_cases i
  exacts [h0, h1, h2, h3, h4]

lemma UOnly'.tup6 {I0 I1 I2 I3 I4 I5 : Type} {K0 : I0 → Quad S N → β} {K1 : I1 → Quad S N → β}
    {K2 : I2 → Quad S N → β} {K3 : I3 → Quad S N → β} {K4 : I4 → Quad S N → β} {K5 : I5 → Quad S N → β}
    (h0 : UOnly' K0) (h1 : UOnly' K1) (h2 : UOnly' K2) (h3 : UOnly' K3) (h4 : UOnly' K4) (h5 : UOnly' K5) :
    ∀ i, UOnly' (tup6 K0 K1 K2 K3 K4 K5 i) := by
  intro i
  fin_cases i
  exacts [h0, h1, h2, h3, h4, h5]

end Tuples

/-- **The family of `R_C`.** -/
lemma UOnly'.rcOp {IA IG : Type} {ωA : IA → RWalk hD RW} {ωG : IG → RWalk hD RW}
    {ωQ ωZ1 ωZ2 : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW}
    {KA : IA → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {KG : IG → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)}
    {KQ KZ1 KZ2 KE : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → Quad S N →
      (Fine → Mat) →L[ℂ] (Fine → Mat)}
    (hA : UOnly' KA) (hG : UOnly' KG) (hQ : UOnly' KQ) (hZ1 : UOnly' KZ1) (hZ2 : UOnly' KZ2) (hE : UOnly' KE) :
    UOnly' (rcOp hD (ωA := ωA) (ωG := ωG) (ωQ := ωQ) (ωZ1 := ωZ1) (ωZ2 := ωZ2) KA KG KQ KZ1 KZ2 KE) := by
  intro ι Φ Φ' hU
  rcases ι with ((j | j) | j) | q
  · have e1 : KA (j.1 0) Φ' = KA (j.1 0) Φ := hA _ Φ Φ' hU
    have e2 : KG (j.1 1) Φ' = KG (j.1 1) Φ := hG _ Φ Φ' hU
    have e3 : KQ (j.1 2) Φ' = KQ (j.1 2) Φ := hQ _ Φ Φ' hU
    simp only [WalkFamilies.rcOp, Sum.elim_inl, e1, e2, e3]
  · have e1 : KA (j.1 0) Φ' = KA (j.1 0) Φ := hA _ Φ Φ' hU
    have e2 : KG (j.1 1) Φ' = KG (j.1 1) Φ := hG _ Φ Φ' hU
    have e3 : KZ1 (j.1 2) Φ' = KZ1 (j.1 2) Φ := hZ1 _ Φ Φ' hU
    simp only [WalkFamilies.rcOp, Sum.elim_inl, Sum.elim_inr, e1, e2, e3]
  · have e1 : KA (j.1 0) Φ' = KA (j.1 0) Φ := hA _ Φ Φ' hU
    have e2 : KZ2 (j.1 1) Φ' = KZ2 (j.1 1) Φ := hZ2 _ Φ Φ' hU
    simp only [WalkFamilies.rcOp, Sum.elim_inl, Sum.elim_inr, e1, e2]
  · simp only [WalkFamilies.rcOp, Sum.elim_inr, hE q Φ Φ' hU]

/-- **`uonly2`**: `uonly` with the diagonal products, the tuples, and the family of `R_C`. -/
macro "uonly2" : tactic => `(tactic| repeat' (first
  | assumption
  | with_reducible apply UOnly'.sumElim
  | with_reducible apply UOnly'.prodK
  | with_reducible apply UOnly'.foldr'
  | with_reducible apply UOnly'.neg'
  | with_reducible apply UOnly'.smul'
  | with_reducible apply UOnly'.add₂
  | with_reducible apply UOnly'.tup2
  | with_reducible apply UOnly'.tup4
  | with_reducible apply UOnly'.tup5
  | with_reducible apply UOnly'.tup6
  | apply UOnly'.pdgK
  | apply UOnly'.rcOp
  | with_reducible apply UOnly'.comp₂
  | exact UOnly'.of_reset (fun _ _ => rfl)
  | apply UOnly'.sumElim
  | apply UOnly'.comp₂))

end WalkFamilies
end CoreLean
