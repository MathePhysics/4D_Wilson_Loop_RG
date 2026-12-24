module

public import CoreLean.GD6

@[expose] public section

/-! # `lem:g-walks`: the families (G4) and (G5)

BALABAN_CORE.tex, proof of `lem:g-walks`, (G4), (G5) (l. 9977–9978):
`T_1`: `DG'_ω · 𝒵^P_□ · 𝒞 · χ · Q'G'_{ω'} · 𝒢_□`, and `T_2` for `ρ₁`: `𝒜_□ · 𝒞 · ρ₁ · Q'G'_ω · 𝒢_□`. The families are formed by
`prod_diag_G` from the families of the factors, given as hypotheses: the global families (`D_κπG_a`, `𝒞`, `Q'πG_a`) and
those of one cube (`𝒵^P_□`, `𝒜_□`, `ρ₁`, `𝒢_□`), with the restriction `χ` (the points of `𝐁` in `□`) as a set `Y(□)`.
* `exp_single`, `exp_global`, `chainComp_four_s1`, `s1_family`, `chainComp_four_const`, `s2_family`. -/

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

/-- **A family of one cube cut down to the cube `q`** is an expansion of its term at `q`. -/
lemma exp_single {Q : Type} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] (KB : Q → Quad S N → E₁ →L[ℂ] E₂) (Φ : Quad S N) (q : Q) :
    IsWalkExpansion (fun x Φ => if (some x : Option Q) = none ∨ some x = some q then KB x Φ else 0) Φ (KB q Φ) := by
  intro f
  have e : (fun x : Q => (if (some x : Option Q) = none ∨ some x = some q then KB x Φ else 0) f) =
      fun x => if x = q then KB q Φ f else 0 := funext fun x => by
    by_cases hx : x = q
    · subst hx; simp
    · rw [if_neg (by simp [hx]), if_neg hx]
      rfl
  show HasSum (fun x : Q => (if (some x : Option Q) = none ∨ some x = some q then KB x Φ else 0) f) _
  rw [e]
  exact hasSum_ite_eq q _

/-- **A global family under the vacuous condition** is an expansion of its operator. -/
lemma exp_global {Q IA : Type} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {KA : IA → Quad S N → E₁ →L[ℂ] E₂} {Φ : Quad S N} {Aop : E₁ →L[ℂ] E₂}
    (h : IsWalkExpansion KA Φ Aop) (q : Q) :
    IsWalkExpansion (fun x Φ => if (none : Option Q) = none ∨ (none : Option Q) = some q then KA x Φ else 0) Φ Aop := by
  intro f
  simp only [true_or, if_true]
  exact h f

omit [NeZero N] in
/-- **Four factors of `0`-forms with the restriction at the third junction.** -/
lemma chainComp_four_s1 (Y : Set (Bp S)) (K : Fin 4 → (Fine → Mat) →L[ℂ] (Fine → Mat)) :
    chainComp 4 (fun _ => Fine → Mat) (restA (fun _ => restCLM S N) ![none, none, none, some Y, none]) K =
      (K 0).comp ((K 1).comp ((K 2).comp ((restCLM S N (⋃ y ∈ Y, (blockOf y : Set Fine))).comp (K 3)))) := by
  ext f x
  rfl

omit [NeZero N] in
/-- **Four factors of `0`-forms without restrictions.** -/
lemma chainComp_four_const (K : Fin 4 → (Fine → Mat) →L[ℂ] (Fine → Mat)) :
    chainComp 4 (fun _ => Fine → Mat) (restA (fun _ => restCLM S N) fun _ => none) K =
      (K 0).comp ((K 1).comp ((K 2).comp (K 3))) := by
  ext f x
  rfl

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- The indices of `s1_family`: the diagonal tuples of the factors with `𝒢_□` attached. -/
abbrev s1Idx {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {I0 Q I2 I3 : Type} (ω0 : I0 → RWalk hD RW) (ω1 : Q → RWalk hD RW) (ω2 : I2 → RWalk hD RW) (ω3 : I3 → RWalk hD RW) (ωZ : Q → RWalk hD RW) : Type :=
  PdgIdx (by norm_num) (tup4 ω0 ω1 ω2 ω3) (tup4 (fun _ : I0 => (none : Option Q)) (fun x : Q => some x) (fun _ : I2 => (none : Option Q)) (fun _ : I3 => (none : Option Q))) 1 (fun x : Q => x) ωZ

/-- **The walks of `s1_family`.** -/
abbrev s1W {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {I0 Q I2 I3 : Type} (ω0 : I0 → RWalk hD RW) (ω1 : Q → RWalk hD RW) (ω2 : I2 → RWalk hD RW) (ω3 : I3 → RWalk hD RW) (ωZ : Q → RWalk hD RW) :
    s1Idx ω0 ω1 ω2 ω3 ωZ → RWalk hD RW :=
  pdgW (by norm_num) (tup4 ω0 ω1 ω2 ω3) (tup4 (fun _ : I0 => (none : Option Q)) (fun x : Q => some x) (fun _ : I2 => (none : Option Q)) (fun _ : I3 => (none : Option Q))) 1 (fun x : Q => x) ωZ

/-- **The terms of `s1_family`.** -/
abbrev s1K {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {I0 Q I2 I3 : Type} {ω0 : I0 → RWalk hD RW} {ω1 : Q → RWalk hD RW} {ω2 : I2 → RWalk hD RW} {ω3 : I3 → RWalk hD RW} {ωZ : Q → RWalk hD RW} (Y : Q → Set (Bp S))
    (K0 : I0 → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K1 : Q → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K2 : I2 → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K3 : I3 → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (KZ : Q → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) :
    s1Idx ω0 ω1 ω2 ω3 ωZ → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
  pdgK (fun q => ![none, none, none, some (Y q), none]) (tup4 K0 K1 K2 K3) KZ

/-- **(G4)**: the diagonal products `A₀ · 𝒵^P_□ · C · 1_{Y(□)} · A₃ · 𝒢_□`. -/
theorem s1_family (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (h28 : 28 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ Sc : ℝ} (hδ : 0 < δ) (hSc : 0 ≤ Sc)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {Q I0 I2 I3 : Type} [Fintype Q]
    {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {B0 : ℝ} {p0 : ℤ}
    (h0 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B0 p0 δ ω0 b0 K0)
    {ω1 : Q → RWalk hD RW} {b1 : Q → ℝ} {K1 : Q → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {B1 : ℝ} {p1 : ℤ}
    (h1 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B1 p1 δ ω1 b1 K1)
    {ω2 : I2 → RWalk hD RW} {b2 : I2 → ℝ} {K2 : I2 → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {B2 : ℝ} {p2 : ℤ}
    (h2 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B2 p2 δ ω2 b2 K2)
    {ω3 : I3 → RWalk hD RW} {b3 : I3 → ℝ} {K3 : I3 → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {B3 : ℝ} {p3 : ℤ}
    (h3 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B3 p3 δ ω3 b3 K3)
    {ωZ : Q → RWalk hD RW} {bZ : Q → ℝ} {KZ : Q → Quad S N → Forms →L[ℂ] (Fine → Mat)} {BZ : ℝ} {pZ : ℤ}
    (hZ : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔 BZ pZ δ ωZ bZ KZ)
    (hp1 : |((p1 + p2 + p3 : ℤ) : ℝ)| ≤ Sc) (hp2 : |((p2 + p3 : ℤ) : ℝ)| ≤ Sc) (hp3 : |((p3 : ℤ) : ℝ)| ≤ Sc)
    (hpZ : |((pZ : ℤ) : ℝ)| ≤ Sc) (Y : Q → Set (Bp S)) :
    (∃ b' : s1Idx ω0 ω1 ω2 ω3 ωZ → ℝ,
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔
          ((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ Sc * countN2 S.L RW *
            (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc * countN2 S.L RW) ^ 3 * (B0 * B1 * B2 * B3) * BZ))
          (p0 + p1 + p2 + p3 + pZ) (δ / 2 / 2)
          (s1W ω0 ω1 ω2 ω3 ωZ) b' (s1K Y K0 K1 K2 K3 KZ)) ∧
      ∀ (Φ : Quad S N) (A0 A2 A3 : (Fine → Mat) →L[ℂ] (Fine → Mat)), Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion K0 Φ A0 → IsWalkExpansion K2 Φ A2 → IsWalkExpansion K3 Φ A3 →
        IsWalkExpansion (s1K (ω0 := ω0) (ω1 := ω1) (ω2 := ω2) (ω3 := ω3) (ωZ := ωZ) Y K0 K1 K2 K3 KZ) Φ (∑ q, (A0.comp ((K1 q Φ).comp (A2.comp
          ((restCLM S N (⋃ y ∈ Y q, (blockOf y : Set Fine))).comp A3)))).comp (KZ q Φ)) := by
  let I : Fin 4 → Type := ![I0, Q, I2, I3]
  let ω : (i : Fin 4) → I i → RWalk hD RW := tup4 ω0 ω1 ω2 ω3
  let b : (i : Fin 4) → I i → ℝ := fun i => match i with
    | 0 => b0
    | 1 => b1
    | 2 => b2
    | 3 => b3
  let K : (i : Fin 4) → I i → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat) := tup4 K0 K1 K2 K3
  let loc : (i : Fin 4) → I i → Option Q := tup4 (fun _ : I0 => (none : Option Q)) (fun x : Q => some x) (fun _ : I2 => (none : Option Q)) (fun _ : I3 => (none : Option Q))
  have hfam : ∀ i : Fin 4, IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 (![B0, B1, B2, B3] i)
      (![p0, p1, p2, p3] i) δ (ω i) (b i) (K i) := by
    intro i
    fin_cases i
    exacts [h0, h1, h2, h3]
  have hp : ∀ i : Fin 4, 1 ≤ i.1 →
      |((∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i ≤ j), ![p0, p1, p2, p3] j : ℤ) : ℝ)| ≤ Sc := by
    intro i hi
    fin_cases i
    · simp at hi
    · have : (Finset.univ.filter (fun j : Fin 4 => (1 : Fin 4) ≤ j)) = {1, 2, 3} := by decide
      simp only [Fin.mk_one, this]
      simpa [Finset.sum_insert, add_assoc] using hp1
    · have : (Finset.univ.filter (fun j : Fin 4 => (2 : Fin 4) ≤ j)) = {2, 3} := by decide
      simp only [Fin.reduceFinMk, this]
      simpa [Finset.sum_insert] using hp2
    · have : (Finset.univ.filter (fun j : Fin 4 => (3 : Fin 4) ≤ j)) = {3} := by decide
      simp only [Fin.reduceFinMk, this, Finset.sum_singleton]
      simpa using hp3
  obtain ⟨⟨b', hF⟩, -, hE⟩ := prod_diag_G G hD RW h28 hsep 4 (by norm_num) hδ hSc hr1 hlog hr2 hr4 𝔔
    ![B0, B1, B2, B3] ![p0, p1, p2, p3] ω b K hfam hp loc 1 (fun x => x) (fun _ => rfl)
    (fun q => ![none, none, none, some (Y q), none]) hZ hpZ
  refine ⟨⟨b', hF.recast ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)⟩, fun Φ A0 A2 A3 hΦ hA0 hA2 hA3 => ?_⟩
  · simp [Fin.prod_univ_four]
  · simp [Fin.sum_univ_four]
  · let Kop : Q → Fin 4 → (Fine → Mat) →L[ℂ] (Fine → Mat) := fun q i => match i with
      | 0 => A0
      | 1 => K1 q Φ
      | 2 => A2
      | 3 => A3
    have hK : ∀ q (i : Fin 4), IsWalkExpansion (fun x Φ => if loc i x = none ∨ loc i x = some q then
        K i x Φ else 0) Φ (Kop q i) := by
      intro q i
      fin_cases i
      exacts [exp_global hA0 q, exp_single K1 Φ q, exp_global hA2 q, exp_global hA3 q]
    have h := hE Φ Kop hΦ hK
    rw [show (∑ q, (chainComp 4 (fun _ => Fine → Mat) (restA (fun _ => restCLM S N)
        ((fun q => ![none, none, none, some (Y q), none]) q)) (Kop q)).comp (KZ q Φ)) =
        ∑ q, (A0.comp ((K1 q Φ).comp (A2.comp
          ((restCLM S N (⋃ y ∈ Y q, (blockOf y : Set Fine))).comp A3)))).comp (KZ q Φ) from
      Finset.sum_congr rfl fun q _ => by rw [chainComp_four_s1]] at h
    exact h

/-- The indices of `s2_family`: the diagonal tuples of the factors with `𝒢_□` attached. -/
abbrev s2Idx {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q I1 I3 : Type} (ω0 : Q → RWalk hD RW) (ω1 : I1 → RWalk hD RW) (ω2 : Q → RWalk hD RW) (ω3 : I3 → RWalk hD RW) (ωZ : Q → RWalk hD RW) : Type :=
  PdgIdx (by norm_num) (tup4 ω0 ω1 ω2 ω3) (tup4 (fun x : Q => some x) (fun _ : I1 => (none : Option Q)) (fun x : Q => some x) (fun _ : I3 => (none : Option Q))) 0 (fun x : Q => x) ωZ

/-- **The walks of `s2_family`.** -/
abbrev s2W {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q I1 I3 : Type} (ω0 : Q → RWalk hD RW) (ω1 : I1 → RWalk hD RW) (ω2 : Q → RWalk hD RW) (ω3 : I3 → RWalk hD RW) (ωZ : Q → RWalk hD RW) :
    s2Idx ω0 ω1 ω2 ω3 ωZ → RWalk hD RW :=
  pdgW (by norm_num) (tup4 ω0 ω1 ω2 ω3) (tup4 (fun x : Q => some x) (fun _ : I1 => (none : Option Q)) (fun x : Q => some x) (fun _ : I3 => (none : Option Q))) 0 (fun x : Q => x) ωZ

/-- **The terms of `s2_family`.** -/
abbrev s2K {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q I1 I3 : Type} {ω0 : Q → RWalk hD RW} {ω1 : I1 → RWalk hD RW} {ω2 : Q → RWalk hD RW} {ω3 : I3 → RWalk hD RW} {ωZ : Q → RWalk hD RW} 
    (K0 : Q → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K1 : I1 → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K2 : Q → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K3 : I3 → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (KZ : Q → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) :
    s2Idx ω0 ω1 ω2 ω3 ωZ → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
  pdgK (fun _ _ => none) (tup4 K0 K1 K2 K3) KZ

/-- **(G5)**: the diagonal products `𝒜_□ · C · ρ₁(□) · A₃ · 𝒢_□`. -/
theorem s2_family (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (h28 : 28 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ Sc : ℝ} (hδ : 0 < δ) (hSc : 0 ≤ Sc)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {Q I1 I3 : Type} [Fintype Q]
    {ω0 : Q → RWalk hD RW} {b0 : Q → ℝ} {K0 : Q → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {B0 : ℝ} {p0 : ℤ}
    (h0 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B0 p0 δ ω0 b0 K0)
    {ω1 : I1 → RWalk hD RW} {b1 : I1 → ℝ} {K1 : I1 → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {B1 : ℝ} {p1 : ℤ}
    (h1 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B1 p1 δ ω1 b1 K1)
    {ω2 : Q → RWalk hD RW} {b2 : Q → ℝ} {K2 : Q → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {B2 : ℝ} {p2 : ℤ}
    (h2 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B2 p2 δ ω2 b2 K2)
    {ω3 : I3 → RWalk hD RW} {b3 : I3 → ℝ} {K3 : I3 → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {B3 : ℝ} {p3 : ℤ}
    (h3 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B3 p3 δ ω3 b3 K3)
    {ωZ : Q → RWalk hD RW} {bZ : Q → ℝ} {KZ : Q → Quad S N → Forms →L[ℂ] (Fine → Mat)} {BZ : ℝ} {pZ : ℤ}
    (hZ : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔 BZ pZ δ ωZ bZ KZ)
    (hp1 : |((p1 + p2 + p3 : ℤ) : ℝ)| ≤ Sc) (hp2 : |((p2 + p3 : ℤ) : ℝ)| ≤ Sc) (hp3 : |((p3 : ℤ) : ℝ)| ≤ Sc)
    (hpZ : |((pZ : ℤ) : ℝ)| ≤ Sc) :
    (∃ b' : s2Idx ω0 ω1 ω2 ω3 ωZ → ℝ,
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔
          ((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ Sc * countN2 S.L RW *
            (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc * countN2 S.L RW) ^ 3 * (B0 * B1 * B2 * B3) * BZ))
          (p0 + p1 + p2 + p3 + pZ) (δ / 2 / 2)
          (s2W ω0 ω1 ω2 ω3 ωZ) b' (s2K  K0 K1 K2 K3 KZ)) ∧
      ∀ (Φ : Quad S N) (A1 A3 : (Fine → Mat) →L[ℂ] (Fine → Mat)), Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion K1 Φ A1 → IsWalkExpansion K3 Φ A3 →
        IsWalkExpansion (s2K (ω0 := ω0) (ω1 := ω1) (ω2 := ω2) (ω3 := ω3) (ωZ := ωZ)  K0 K1 K2 K3 KZ) Φ (∑ q, ((K0 q Φ).comp (A1.comp ((K2 q Φ).comp A3))).comp (KZ q Φ)) := by
  let I : Fin 4 → Type := ![Q, I1, Q, I3]
  let ω : (i : Fin 4) → I i → RWalk hD RW := tup4 ω0 ω1 ω2 ω3
  let b : (i : Fin 4) → I i → ℝ := fun i => match i with
    | 0 => b0
    | 1 => b1
    | 2 => b2
    | 3 => b3
  let K : (i : Fin 4) → I i → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat) := tup4 K0 K1 K2 K3
  let loc : (i : Fin 4) → I i → Option Q := tup4 (fun x : Q => some x) (fun _ : I1 => (none : Option Q)) (fun x : Q => some x) (fun _ : I3 => (none : Option Q))
  have hfam : ∀ i : Fin 4, IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 (![B0, B1, B2, B3] i)
      (![p0, p1, p2, p3] i) δ (ω i) (b i) (K i) := by
    intro i
    fin_cases i
    exacts [h0, h1, h2, h3]
  have hp : ∀ i : Fin 4, 1 ≤ i.1 →
      |((∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i ≤ j), ![p0, p1, p2, p3] j : ℤ) : ℝ)| ≤ Sc := by
    intro i hi
    fin_cases i
    · simp at hi
    · have : (Finset.univ.filter (fun j : Fin 4 => (1 : Fin 4) ≤ j)) = {1, 2, 3} := by decide
      simp only [Fin.mk_one, this]
      simpa [Finset.sum_insert, add_assoc] using hp1
    · have : (Finset.univ.filter (fun j : Fin 4 => (2 : Fin 4) ≤ j)) = {2, 3} := by decide
      simp only [Fin.reduceFinMk, this]
      simpa [Finset.sum_insert] using hp2
    · have : (Finset.univ.filter (fun j : Fin 4 => (3 : Fin 4) ≤ j)) = {3} := by decide
      simp only [Fin.reduceFinMk, this, Finset.sum_singleton]
      simpa using hp3
  obtain ⟨⟨b', hF⟩, -, hE⟩ := prod_diag_G G hD RW h28 hsep 4 (by norm_num) hδ hSc hr1 hlog hr2 hr4 𝔔
    ![B0, B1, B2, B3] ![p0, p1, p2, p3] ω b K hfam hp loc 0 (fun x => x) (fun _ => rfl) (fun _ _ => none) hZ hpZ
  refine ⟨⟨b', hF.recast ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)⟩, fun Φ A1 A3 hΦ hA1 hA3 => ?_⟩
  · simp [Fin.prod_univ_four]
  · simp [Fin.sum_univ_four]
  · let Kop : Q → Fin 4 → (Fine → Mat) →L[ℂ] (Fine → Mat) := fun q i => match i with
      | 0 => K0 q Φ
      | 1 => A1
      | 2 => K2 q Φ
      | 3 => A3
    have hK : ∀ q (i : Fin 4), IsWalkExpansion (fun x Φ => if loc i x = none ∨ loc i x = some q then
        K i x Φ else 0) Φ (Kop q i) := by
      intro q i
      fin_cases i
      exacts [exp_single K0 Φ q, exp_global hA1 q, exp_single K2 Φ q, exp_global hA3 q]
    have h := hE Φ Kop hΦ hK
    rw [show (∑ q, (chainComp 4 (fun _ => Fine → Mat) (restA (fun _ => restCLM S N) ((fun _ _ => none) q))
        (Kop q)).comp (KZ q Φ)) = ∑ q, ((K0 q Φ).comp (A1.comp ((K2 q Φ).comp A3))).comp (KZ q Φ) from
      Finset.sum_congr rfl fun q _ => by rw [chainComp_four_const]] at h
    exact h

end WalkFamilies
end CoreLean

end
