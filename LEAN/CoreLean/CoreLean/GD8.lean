module

public import CoreLean.GD7

@[expose] public section

/-! # `lem:g-walks`: the families (G6) and (G7)

BALABAN_CORE.tex, proof of `lem:g-walks`, (G6), (G7) (l. 9979): `T_2` for `ρ₂`:
`𝒜_□ · 𝒞 · χ_□Q'G'_ω · G'_{ω'} · 𝒵^ρ_□ · Q'G'_{ω''} · 𝒢_□` and `𝒜_□ · 𝒞 · χ_□Q'G'_ω · 𝒵^{ρ′}_□ · Q'G'_{ω'} · 𝒢_□`, with
the restriction `χ_□` as a set `Y(□)` at the junction after `𝒞`.
* `chainComp_six_s3`, `s3a_family`, `chainComp_five_s3`, `s3b_family`. -/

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
local notation "CL" => (Fine → Mat) →L[ℂ] (Fine → Mat)

omit [NeZero N] in
lemma chainComp_six_s3 (Y : Set (Bp S)) (K : Fin 6 → CL) :
    chainComp 6 (fun _ => Fine → Mat) (restA (fun _ => restCLM S N) ![none, none, some Y, none, none, none, none]) K =
      (K 0).comp ((K 1).comp ((restCLM S N (⋃ y ∈ Y, (blockOf y : Set Fine))).comp
        ((K 2).comp ((K 3).comp ((K 4).comp (K 5)))))) := by
  ext f x
  rfl

omit [NeZero N] in
lemma chainComp_five_s3 (Y : Set (Bp S)) (K : Fin 5 → CL) :
    chainComp 5 (fun _ => Fine → Mat) (restA (fun _ => restCLM S N) ![none, none, some Y, none, none, none]) K =
      (K 0).comp ((K 1).comp ((restCLM S N (⋃ y ∈ Y, (blockOf y : Set Fine))).comp
        ((K 2).comp ((K 3).comp (K 4))))) := by
  ext f x
  rfl

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- The indices of `s3a_family`: the diagonal tuples of the factors with `𝒢_□` attached. -/
abbrev s3aIdx {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q I1 I2 I3 I5 : Type} (ω0 : Q → RWalk hD RW) (ω1 : I1 → RWalk hD RW) (ω2 : I2 → RWalk hD RW) (ω3 : I3 → RWalk hD RW) (ω4 : Q → RWalk hD RW) (ω5 : I5 → RWalk hD RW) (ωZ : Q → RWalk hD RW) : Type :=
  PdgIdx (by norm_num) (tup6 ω0 ω1 ω2 ω3 ω4 ω5) (tup6 (fun x : Q => some x) (fun _ : I1 => (none : Option Q)) (fun _ : I2 => (none : Option Q)) (fun _ : I3 => (none : Option Q)) (fun x : Q => some x) (fun _ : I5 => (none : Option Q))) 0 (fun x : Q => x) ωZ

/-- **The walks of `s3a_family`.** -/
abbrev s3aW {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q I1 I2 I3 I5 : Type} (ω0 : Q → RWalk hD RW) (ω1 : I1 → RWalk hD RW) (ω2 : I2 → RWalk hD RW) (ω3 : I3 → RWalk hD RW) (ω4 : Q → RWalk hD RW) (ω5 : I5 → RWalk hD RW) (ωZ : Q → RWalk hD RW) :
    s3aIdx ω0 ω1 ω2 ω3 ω4 ω5 ωZ → RWalk hD RW :=
  pdgW (by norm_num) (tup6 ω0 ω1 ω2 ω3 ω4 ω5) (tup6 (fun x : Q => some x) (fun _ : I1 => (none : Option Q)) (fun _ : I2 => (none : Option Q)) (fun _ : I3 => (none : Option Q)) (fun x : Q => some x) (fun _ : I5 => (none : Option Q))) 0 (fun x : Q => x) ωZ

/-- **The terms of `s3a_family`.** -/
abbrev s3aK {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q I1 I2 I3 I5 : Type} {ω0 : Q → RWalk hD RW} {ω1 : I1 → RWalk hD RW} {ω2 : I2 → RWalk hD RW} {ω3 : I3 → RWalk hD RW} {ω4 : Q → RWalk hD RW} {ω5 : I5 → RWalk hD RW} {ωZ : Q → RWalk hD RW} (Y : Q → Set (Bp S))
    (K0 : Q → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K1 : I1 → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K2 : I2 → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K3 : I3 → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K4 : Q → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K5 : I5 → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (KZ : Q → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) :
    s3aIdx ω0 ω1 ω2 ω3 ω4 ω5 ωZ → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
  pdgK (fun q => ![none, none, some (Y q), none, none, none, none]) (tup6 K0 K1 K2 K3 K4 K5) KZ

/-- **(G6)**: the diagonal products `𝒜_□ · C · 1_{Y(□)} · A₂ · A₃ · 𝒵^ρ_□ · A₅ · 𝒢_□`. -/
theorem s3a_family (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (h28 : 28 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ Sc : ℝ} (hδ : 0 < δ) (hSc : 0 ≤ Sc)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {Q I1 I2 I3 I5 : Type} [Fintype Q]
    {ω0 : Q → RWalk hD RW} {b0 : Q → ℝ} {K0 : Q → Quad S N → CL} {B0 : ℝ} {p0 : ℤ}
    (h0 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B0 p0 δ ω0 b0 K0)
    {ω1 : I1 → RWalk hD RW} {b1 : I1 → ℝ} {K1 : I1 → Quad S N → CL} {B1 : ℝ} {p1 : ℤ}
    (h1 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B1 p1 δ ω1 b1 K1)
    {ω2 : I2 → RWalk hD RW} {b2 : I2 → ℝ} {K2 : I2 → Quad S N → CL} {B2 : ℝ} {p2 : ℤ}
    (h2 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B2 p2 δ ω2 b2 K2)
    {ω3 : I3 → RWalk hD RW} {b3 : I3 → ℝ} {K3 : I3 → Quad S N → CL} {B3 : ℝ} {p3 : ℤ}
    (h3 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B3 p3 δ ω3 b3 K3)
    {ω4 : Q → RWalk hD RW} {b4 : Q → ℝ} {K4 : Q → Quad S N → CL} {B4 : ℝ} {p4 : ℤ}
    (h4 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B4 p4 δ ω4 b4 K4)
    {ω5 : I5 → RWalk hD RW} {b5 : I5 → ℝ} {K5 : I5 → Quad S N → CL} {B5 : ℝ} {p5 : ℤ}
    (h5 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B5 p5 δ ω5 b5 K5)
    {ωZ : Q → RWalk hD RW} {bZ : Q → ℝ} {KZ : Q → Quad S N → Forms →L[ℂ] (Fine → Mat)} {BZ : ℝ} {pZ : ℤ}
    (hZ : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔 BZ pZ δ ωZ bZ KZ)
    (hp : ∀ i : Fin 6, 1 ≤ i.1 →
      |((∑ j ∈ Finset.univ.filter (fun j : Fin 6 => i ≤ j), ![p0, p1, p2, p3, p4, p5] j : ℤ) : ℝ)| ≤ Sc)
    (hpZ : |((pZ : ℤ) : ℝ)| ≤ Sc) (Y : Q → Set (Bp S)) :
    (∃ b' : s3aIdx ω0 ω1 ω2 ω3 ω4 ω5 ωZ → ℝ,
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔
          ((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ Sc * countN2 S.L RW *
            (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc * countN2 S.L RW) ^ 5 *
              (B0 * B1 * B2 * B3 * B4 * B5) * BZ))
          (p0 + p1 + p2 + p3 + p4 + p5 + pZ) (δ / 2 / 2)
          (s3aW ω0 ω1 ω2 ω3 ω4 ω5 ωZ) b' (s3aK Y K0 K1 K2 K3 K4 K5 KZ)) ∧
      ∀ (Φ : Quad S N) (A1 A2 A3 A5 : CL), Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion K1 Φ A1 → IsWalkExpansion K2 Φ A2 → IsWalkExpansion K3 Φ A3 → IsWalkExpansion K5 Φ A5 →
        IsWalkExpansion (s3aK (ω0 := ω0) (ω1 := ω1) (ω2 := ω2) (ω3 := ω3) (ω4 := ω4) (ω5 := ω5) (ωZ := ωZ) Y K0 K1 K2 K3 K4 K5 KZ) Φ (∑ q, ((K0 q Φ).comp (A1.comp ((restCLM S N (⋃ y ∈ Y q, (blockOf y : Set Fine))).comp (A2.comp (A3.comp ((K4 q Φ).comp A5)))))).comp (KZ q Φ)) := by
  let I : Fin 6 → Type := ![Q, I1, I2, I3, Q, I5]
  let ω : (i : Fin 6) → I i → RWalk hD RW := tup6 ω0 ω1 ω2 ω3 ω4 ω5
  let b : (i : Fin 6) → I i → ℝ := fun i => match i with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5
  let K : (i : Fin 6) → I i → Quad S N → CL := tup6 K0 K1 K2 K3 K4 K5
  let loc : (i : Fin 6) → I i → Option Q := tup6 (fun x : Q => some x) (fun _ : I1 => (none : Option Q)) (fun _ : I2 => (none : Option Q)) (fun _ : I3 => (none : Option Q)) (fun x : Q => some x) (fun _ : I5 => (none : Option Q))
  have hfam : ∀ i : Fin 6, IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 (![B0, B1, B2, B3, B4, B5] i)
      (![p0, p1, p2, p3, p4, p5] i) δ (ω i) (b i) (K i) := by
    intro i
    fin_cases i
    exacts [h0, h1, h2, h3, h4, h5]
  obtain ⟨⟨b', hF⟩, -, hE⟩ := prod_diag_G G hD RW h28 hsep 6 (by norm_num) hδ hSc hr1 hlog hr2 hr4 𝔔
    ![B0, B1, B2, B3, B4, B5] ![p0, p1, p2, p3, p4, p5] ω b K hfam hp loc 0 (fun x => x) (fun _ => rfl)
    (fun q => ![none, none, some (Y q), none, none, none, none]) hZ hpZ
  refine ⟨⟨b', hF.recast ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)⟩,
    fun Φ A1 A2 A3 A5 hΦ hA1 hA2 hA3 hA5 => ?_⟩
  · rw [Fin.prod_univ_six]; rfl
  · simp [Fin.sum_univ_succ]
    ring
  · let Kop : Q → Fin 6 → CL := fun q i => match i with
      | 0 => K0 q Φ | 1 => A1 | 2 => A2 | 3 => A3 | 4 => K4 q Φ | 5 => A5
    have hK : ∀ q (i : Fin 6), IsWalkExpansion (fun x Φ => if loc i x = none ∨ loc i x = some q then
        K i x Φ else 0) Φ (Kop q i) := by
      intro q i
      fin_cases i
      exacts [exp_single K0 Φ q, exp_global hA1 q, exp_global hA2 q, exp_global hA3 q, exp_single K4 Φ q,
        exp_global hA5 q]
    have h := hE Φ Kop hΦ hK
    rw [show (∑ q, (chainComp 6 (fun _ => Fine → Mat) (restA (fun _ => restCLM S N)
        ((fun q => ![none, none, some (Y q), none, none, none, none]) q)) (Kop q)).comp (KZ q Φ)) =
        ∑ q, ((K0 q Φ).comp (A1.comp ((restCLM S N (⋃ y ∈ Y q, (blockOf y : Set Fine))).comp (A2.comp (A3.comp ((K4 q Φ).comp A5)))))).comp (KZ q Φ) from
      Finset.sum_congr rfl fun q _ => by rw [chainComp_six_s3]] at h
    exact h

/-- The indices of `s3b_family`: the diagonal tuples of the factors with `𝒢_□` attached. -/
abbrev s3bIdx {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q I1 I2 I4 : Type} (ω0 : Q → RWalk hD RW) (ω1 : I1 → RWalk hD RW) (ω2 : I2 → RWalk hD RW) (ω3 : Q → RWalk hD RW) (ω4 : I4 → RWalk hD RW) (ωZ : Q → RWalk hD RW) : Type :=
  PdgIdx (by norm_num) (tup5 ω0 ω1 ω2 ω3 ω4) (tup5 (fun x : Q => some x) (fun _ : I1 => (none : Option Q)) (fun _ : I2 => (none : Option Q)) (fun x : Q => some x) (fun _ : I4 => (none : Option Q))) 0 (fun x : Q => x) ωZ

/-- **The walks of `s3b_family`.** -/
abbrev s3bW {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q I1 I2 I4 : Type} (ω0 : Q → RWalk hD RW) (ω1 : I1 → RWalk hD RW) (ω2 : I2 → RWalk hD RW) (ω3 : Q → RWalk hD RW) (ω4 : I4 → RWalk hD RW) (ωZ : Q → RWalk hD RW) :
    s3bIdx ω0 ω1 ω2 ω3 ω4 ωZ → RWalk hD RW :=
  pdgW (by norm_num) (tup5 ω0 ω1 ω2 ω3 ω4) (tup5 (fun x : Q => some x) (fun _ : I1 => (none : Option Q)) (fun _ : I2 => (none : Option Q)) (fun x : Q => some x) (fun _ : I4 => (none : Option Q))) 0 (fun x : Q => x) ωZ

/-- **The terms of `s3b_family`.** -/
abbrev s3bK {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q I1 I2 I4 : Type} {ω0 : Q → RWalk hD RW} {ω1 : I1 → RWalk hD RW} {ω2 : I2 → RWalk hD RW} {ω3 : Q → RWalk hD RW} {ω4 : I4 → RWalk hD RW} {ωZ : Q → RWalk hD RW} (Y : Q → Set (Bp S))
    (K0 : Q → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K1 : I1 → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K2 : I2 → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K3 : Q → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K4 : I4 → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (KZ : Q → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) :
    s3bIdx ω0 ω1 ω2 ω3 ω4 ωZ → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
  pdgK (fun q => ![none, none, some (Y q), none, none, none]) (tup5 K0 K1 K2 K3 K4) KZ

/-- **(G7)**: the diagonal products `𝒜_□ · C · 1_{Y(□)} · A₂ · 𝒵^{ρ′}_□ · A₄ · 𝒢_□`. -/
theorem s3b_family (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (h28 : 28 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ Sc : ℝ} (hδ : 0 < δ) (hSc : 0 ≤ Sc)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {Q I1 I2 I4 : Type} [Fintype Q]
    {ω0 : Q → RWalk hD RW} {b0 : Q → ℝ} {K0 : Q → Quad S N → CL} {B0 : ℝ} {p0 : ℤ}
    (h0 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B0 p0 δ ω0 b0 K0)
    {ω1 : I1 → RWalk hD RW} {b1 : I1 → ℝ} {K1 : I1 → Quad S N → CL} {B1 : ℝ} {p1 : ℤ}
    (h1 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B1 p1 δ ω1 b1 K1)
    {ω2 : I2 → RWalk hD RW} {b2 : I2 → ℝ} {K2 : I2 → Quad S N → CL} {B2 : ℝ} {p2 : ℤ}
    (h2 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B2 p2 δ ω2 b2 K2)
    {ω3 : Q → RWalk hD RW} {b3 : Q → ℝ} {K3 : Q → Quad S N → CL} {B3 : ℝ} {p3 : ℤ}
    (h3 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B3 p3 δ ω3 b3 K3)
    {ω4 : I4 → RWalk hD RW} {b4 : I4 → ℝ} {K4 : I4 → Quad S N → CL} {B4 : ℝ} {p4 : ℤ}
    (h4 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B4 p4 δ ω4 b4 K4)
    {ωZ : Q → RWalk hD RW} {bZ : Q → ℝ} {KZ : Q → Quad S N → Forms →L[ℂ] (Fine → Mat)} {BZ : ℝ} {pZ : ℤ}
    (hZ : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔 BZ pZ δ ωZ bZ KZ)
    (hp : ∀ i : Fin 5, 1 ≤ i.1 →
      |((∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i ≤ j), ![p0, p1, p2, p3, p4] j : ℤ) : ℝ)| ≤ Sc)
    (hpZ : |((pZ : ℤ) : ℝ)| ≤ Sc) (Y : Q → Set (Bp S)) :
    (∃ b' : s3bIdx ω0 ω1 ω2 ω3 ω4 ωZ → ℝ,
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔
          ((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ Sc * countN2 S.L RW *
            (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc * countN2 S.L RW) ^ 4 *
              (B0 * B1 * B2 * B3 * B4) * BZ))
          (p0 + p1 + p2 + p3 + p4 + pZ) (δ / 2 / 2)
          (s3bW ω0 ω1 ω2 ω3 ω4 ωZ) b' (s3bK Y K0 K1 K2 K3 K4 KZ)) ∧
      ∀ (Φ : Quad S N) (A1 A2 A4 : CL), Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion K1 Φ A1 → IsWalkExpansion K2 Φ A2 → IsWalkExpansion K4 Φ A4 →
        IsWalkExpansion (s3bK (ω0 := ω0) (ω1 := ω1) (ω2 := ω2) (ω3 := ω3) (ω4 := ω4) (ωZ := ωZ) Y K0 K1 K2 K3 K4 KZ) Φ (∑ q, ((K0 q Φ).comp (A1.comp ((restCLM S N (⋃ y ∈ Y q, (blockOf y : Set Fine))).comp (A2.comp ((K3 q Φ).comp A4))))).comp (KZ q Φ)) := by
  let I : Fin 5 → Type := ![Q, I1, I2, Q, I4]
  let ω : (i : Fin 5) → I i → RWalk hD RW := tup5 ω0 ω1 ω2 ω3 ω4
  let b : (i : Fin 5) → I i → ℝ := fun i => match i with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4
  let K : (i : Fin 5) → I i → Quad S N → CL := tup5 K0 K1 K2 K3 K4
  let loc : (i : Fin 5) → I i → Option Q := tup5 (fun x : Q => some x) (fun _ : I1 => (none : Option Q)) (fun _ : I2 => (none : Option Q)) (fun x : Q => some x) (fun _ : I4 => (none : Option Q))
  have hfam : ∀ i : Fin 5, IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 (![B0, B1, B2, B3, B4] i)
      (![p0, p1, p2, p3, p4] i) δ (ω i) (b i) (K i) := by
    intro i
    fin_cases i
    exacts [h0, h1, h2, h3, h4]
  obtain ⟨⟨b', hF⟩, -, hE⟩ := prod_diag_G G hD RW h28 hsep 5 (by norm_num) hδ hSc hr1 hlog hr2 hr4 𝔔
    ![B0, B1, B2, B3, B4] ![p0, p1, p2, p3, p4] ω b K hfam hp loc 0 (fun x => x) (fun _ => rfl)
    (fun q => ![none, none, some (Y q), none, none, none]) hZ hpZ
  refine ⟨⟨b', hF.recast ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)⟩, fun Φ A1 A2 A4 hΦ hA1 hA2 hA4 => ?_⟩
  · rw [Fin.prod_univ_five]; rfl
  · simp [Fin.sum_univ_succ]
    ring
  · let Kop : Q → Fin 5 → CL := fun q i => match i with
      | 0 => K0 q Φ | 1 => A1 | 2 => A2 | 3 => K3 q Φ | 4 => A4
    have hK : ∀ q (i : Fin 5), IsWalkExpansion (fun x Φ => if loc i x = none ∨ loc i x = some q then
        K i x Φ else 0) Φ (Kop q i) := by
      intro q i
      fin_cases i
      exacts [exp_single K0 Φ q, exp_global hA1 q, exp_global hA2 q, exp_single K3 Φ q, exp_global hA4 q]
    have h := hE Φ Kop hΦ hK
    rw [show (∑ q, (chainComp 5 (fun _ => Fine → Mat) (restA (fun _ => restCLM S N)
        ((fun q => ![none, none, some (Y q), none, none, none]) q)) (Kop q)).comp (KZ q Φ)) =
        ∑ q, ((K0 q Φ).comp (A1.comp ((restCLM S N (⋃ y ∈ Y q, (blockOf y : Set Fine))).comp (A2.comp ((K3 q Φ).comp A4))))).comp (KZ q Φ) from
      Finset.sum_congr rfl fun q _ => by rw [chainComp_five_s3]] at h
    exact h

end WalkFamilies
end CoreLean

end
