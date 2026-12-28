module

public import CoreLean.LW2a
public import CoreLean.MW2e10
public import CoreLean.FamE
public import CoreLean.US8c

@[expose] public section

/-! # `lem:unit-second-entry`, US15f7a: the bodies of the statements of the lemmata of the proof

The statements of the lemmata used by `unit_second_entry_T'` after their constants, as definitions with the constants
as parameters (their text verbatim), so that the proof on one walk sequence can take them as hypotheses.
* `WSBody`, `LWBody`, `LUBody`, `FWBody`, `C2Body`, `QGBody`, `Q5Body`, `BIWBody`, `VWBody`, `SWEBody`, `PWBody`,
  `DWBody`, `VUBody`, `GCBody`, `CTBody`, `CUBody`, `JUBody`. -/

open scoped Matrix.Norms.L2Operator

set_option autoImplicit false

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge SmallFieldBlocks
  PairConcrete SmallFieldDecay
open Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

/-- The body of the statement of `WalkStructureStatementT` after its constants. -/
def WSBody {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (β : ℝ) (RW : ℕ) (hRW : 2 ≤ RW) (m₀ e₀ mw : ℕ) (aw cw Bsf Bw δsf : ℝ) : Prop :=
  ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
  let 𝔔 := Qw (hM := hM) (hR := hR) (N := N) G cw
  let D := S.ef ⁻¹' ΩD
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD aw Φ.U
  let Cinv := fun U : Config N (SequenceAverages.N0 S) => LinearMap.toContinuousLinearMap (blockSiteInverse hG S D U)
  let Gv := fun U : Config N (SequenceAverages.N0 S) => LinearMap.toContinuousLinearMap
    (SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 D (PairConcrete.aC_ne S))
  -- `lem:scalar-block-inverse-walks`
  (∃ b : sbiIT hD RW hRW → ℝ,
    IsWalkFamily G pointDataKind pointDataKind 𝔔 (2 * Bsf) (-4) (δsf / 2 ^ 8) (sbiWT hD RW hRW) b
      (sbiKT hG hme heM hD RW hRW) ∧
    ∀ Φ, good Φ → IsWalkExpansion (sbiKT hG hme heM hD RW hRW) Φ (Cinv Φ.U)) ∧
  -- `lem:g-walks`
  (∃ b : gwsIdx hD RW hRW → ℝ,
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (2 * Bw) 1 (δsf / 2 ^ 12) (gwsW hD RW hRW) b
      (gwsK hme heM hD G hG RW hRW) ∧
    ∀ Φ, good Φ → IsWalkExpansion (gwsK hme heM hD G hG RW hRW) Φ (Gv Φ.U)) ∧
  -- `thm:walk-structure`
  (∃ b : sbiIT hD RW hRW → ℝ,
    IsWalkFamily G pointDataKind pointDataKind 𝔔 (2 * Bw) (-4) (δsf / 2 ^ 17) (sbiWT hD RW hRW) b
      (sbiKT hG hme heM hD RW hRW) ∧
    ∀ Φ, good Φ → IsWalkExpansion (sbiKT hG hme heM hD RW hRW) Φ (Cinv Φ.U)) ∧
  ∃ b : gwsIdx hD RW hRW → ℝ,
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (2 * Bw) 1 (δsf / 2 ^ 17) (gwsW hD RW hRW) b
      (gwsK hme heM hD G hG RW hRW) ∧
    ∀ Φ, good Φ → IsWalkExpansion (gwsK hme heM hD G hG RW hRW) Φ (Gv Φ.U)

/-- The body of the statement of `LandauWalksStatementT'` after its constants. -/
def LWBody {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (β : ℝ) (RW : ℕ) (hRW : 2 ≤ RW) (m₀ e₀ mw : ℕ) (aw ccube δ₀ : ℝ) (mM : ℕ) (Kθ Kπ Cπ : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ →
    (R₀.toContSeq).c1 (1 / 2) (δ₀ / 2 ^ 17) * countN2 R₀.L RW * (Kθ * γ) ≤ 1 / 2 →
  ∀ S : SeqDom, S.L = R₀.L → S.mM = mM → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
  let 𝔔 := QvT (hM := hM) (hR := hR) (N := N) G ccube γ β
  let D := S.ef ⁻¹' ΩD
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD aw Φ.U ∧
    (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
  let F1 := Form1 N (SequenceAverages.N0 S)
  let E3 := Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
  let Gv := fun U : Config N (SequenceAverages.N0 S) =>
    SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (PairConcrete.aC_ne S)
  -- (i)
  (∃ b : ProdIdx (dwTW hD RW hRW) (vwTIIW hD RW hRW) → ℝ,
    IsWalkFamily G (fieldKind1 β) (fieldKind1 β) 𝔔 (Kθ * γ) 0 (δ₀ / 2 ^ 16) (lwTRW hD RW hRW) b
    (lwTRK hG hme heM hD RW hRW) ∧
    ∀ Φ, good Φ → ∃ Rop : F1 →L[ℂ] F1, IsWalkExpansion (lwTRK hG hme heM hD RW hRW) Φ Rop ∧
      ∀ A, SequenceOperators.piF1 hG D A = A → Rop A = Gv Φ.U (deltaPiD hG D Φ A)) ∧
  -- (ii)
  (∃ b : gwsIdx hD RW hRW ⊕ lwJP (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW) → ℝ,
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 Cπ 1 (δ₀ / 2 ^ 18) (Sum.elim (gwsW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW))) b
    (lwKU (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)) ∧
    ∀ Φ, good Φ → IsWalkExpansion (lwKU (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)) Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ))) ∧
  (∃ b : lwJP (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW) → ℝ,
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (Kπ * γ) 1 (δ₀ / 2 ^ 18) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW)) b
    (lwKP (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)) ∧
    ∀ Φ, good Φ → IsWalkExpansion (lwKP (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (gwsW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)) Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ - Gv Φ.U))) ∧
  (∃ b : dwTI hD RW hRW ⊕ lwJP (dwTW hD RW hRW) (vwTIIW hD RW hRW) (dwTW hD RW hRW) → ℝ,
    (∀ i, ((Sum.elim (dwTW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (dwTW hD RW hRW))) i).last.2 = 0) ∧ IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 Cπ 1 (δ₀ / 2 ^ 18) (Sum.elim (dwTW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (dwTW hD RW hRW))) b
    (lwKU (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (dwTW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (dwTK hme heM hD G hG RW hRW)) ∧
    ∀ Φ, good Φ → IsWalkExpansion (lwKU (ωW' := (dwTW hD RW hRW)) (ωV := (vwTIIW hD RW hRW)) (ωF := (dwTW hD RW hRW)) (dwTK hme heM hD G hG RW hRW) (vwTIIK hG hme heM hD RW hRW) (dwTK hme heM hD G hG RW hRW)) Φ (LinearMap.toContinuousLinearMap (gpiD hG D Φ ∘ₗ fSource Φ.U))) ∧
  -- (iii)
  ∀ Φ, good Φ → IsUnit (ckern (SequenceOperators.piF1 hG D)
    (SFBounds.DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (PairConcrete.aC_ne S) -
      deltaPiD hG D Φ))

/-- The body of the statement of `LocalUnitsStatement` after its constants. -/
def LUBody {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (β δ₀ : ℝ) (m₀ e₀ mw : ℕ) (Mst ccube cw Clf : ℝ) (mM : ℕ) (Cu : ℝ) : Prop :=
  ∀ S : SeqDom, S.mM = mM →
  ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    WalkSetting R₀ m₀ e₀ mw Mst S e m' → 16 ≤ ellT S.L S.mT →
  ∀ (RW : ℕ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD), S.IsWide ΩD →
  let 𝔔 := Qu (hM := hM) (hR := hR) (N := N) G ccube
  let D := {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}
  let h := fun q : Cube S hM hR => hWDir S hM hR hD q
  let h2 := fun q : Cube S hM hR => fun x => h q x ^ 2
  let hbar2 := fun (q : Cube S hM hR) (c : SequenceIndex.LBond S) =>
    (((h q (BlockFormDirichlet.LayerBump.initialFine S c)) ^ 2 : ℝ) : ℂ)
  let a := PairConcrete.aC S
  let inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop := fun _ => True
  let lg : (Matrix (Fin N) (Fin N) ℂ)ˣ → Mat := fun W => LogM (W : Mat)
  let clm := fun {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (f : X →ₗ[ℂ] Y) => LinearMap.toContinuousLinearMap f
  -- (i)
  (IsLocalDomains G 𝔔 ∧ ∀ q, 𝔔 q 0 ⊆ Qw (hM := hM) (hR := hR) (N := N) G cw q 0) ∧
  -- (ii) the local factors
  (∀ ω : D → RWalk hD RW, (∀ q, (ω q).cubes = [(q.1, 0)]) →
    (∃ b : D → ℝ, IsWalkFamily G (fieldKind β) sourceKind1 𝔔 Clf 0 (δ₀ / 4) ω b
        (fun q Φ => clm (D0L a Φ.U ∘ₗ hmulL (h2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn (fieldKind β) (S.ef ⁻¹' ΩD) (fun (q : D) Φ => clm (D0L a Φ.U ∘ₗ hmulL (h2 q.1))) Φ
          (clm (D0L a Φ.U))) ∧
    (∃ b : D → ℝ, IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 Clf 0 (δ₀ / 4) ω b
        (fun q Φ => clm (Ds1L a Φ.U ∘ₗ HL (h2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn (fieldKind1 β) (S.ef ⁻¹' ΩD) (fun (q : D) Φ => clm (Ds1L a Φ.U ∘ₗ HL (h2 q.1))) Φ
          (clm (Ds1L a Φ.U))) ∧
    (∃ b : D → ℝ, IsWalkFamily G (fieldKind β) pointDataKind 𝔔 Clf 1 (δ₀ / 4) ω b
        (fun q Φ => clm (Qd S Φ.U * hmulL (h2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn (fieldKind β) (S.ef ⁻¹' ΩD) (fun (q : D) Φ => clm (Qd S Φ.U * hmulL (h2 q.1))) Φ
          (clm (Qd S Φ.U))) ∧
    (∃ b : D → ℝ, IsWalkFamily G (fieldKind1 β) (dataKind S) 𝔔 Clf 1 (δ₀ / 4) ω b
        (fun q Φ => clm (Qseq S inN lg Φ.U ∘ₗ HL (h2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn (fieldKind1 β) (S.ef ⁻¹' ΩD) (fun (q : D) Φ => clm (Qseq S inN lg Φ.U ∘ₗ HL (h2 q.1))) Φ
          (clm (Qseq S inN lg Φ.U))) ∧
    (∃ b : D → ℝ, IsWalkFamily G pointDataKind sourceKind 𝔔 Clf 0 (δ₀ / 4) ω b
        (fun q Φ => clm (Qsd S Φ.U * hmulL (h2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn pointDataKind (S.ef ⁻¹' ΩD) (fun (q : D) Φ => clm (Qsd S Φ.U * hmulL (h2 q.1))) Φ
          (clm (Qsd S Φ.U))) ∧
    (∃ b : D → ℝ, IsWalkFamily G (dataKind S) sourceKind1 𝔔 Clf 0 (δ₀ / 4) ω b
        (fun q Φ => clm (QseqStar S inN lg Φ.U ∘ₗ mulW (hbar2 q.1))) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansionOn (dataKind S) (S.ef ⁻¹' ΩD) (fun (q : D) Φ => clm (QseqStar S inN lg Φ.U ∘ₗ mulW (hbar2 q.1)))
          Φ (clm (QseqStar S inN lg Φ.U)))) ∧
  -- (iii) the units
  ∀ ω : D → RWalk hD RW, (∀ q, (ω q).cubes = [(q.1, 0)]) →
  let Uq := fun (q : D) (Φ : Quad S N) => clm (unitU (hD := hD) hme heM hG q.1 Φ.U)
  let Vq := fun (q : D) (Φ : Quad S N) => clm (unitV (hD := hD) hme heM hG q.1 Φ.U)
  (∃ b : D → ℝ, IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 Cu 1 (δ₀ / 4) ω b Uq) ∧
  ∃ b : D → ℝ, IsWalkFamily G (divKind β) sourceKind1 𝔔 Cu 0 (δ₀ / 4) ω b Vq

/-- The body of the statement of `frame_walk_data` after its constants. -/
def FWBody {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ) (m₀ : ℕ) (a : ℝ) : Prop :=
  ∀ S : SeqDom, S.L = L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), 2 ≤ e → m₀ ≤ m' →
        21 * L ≤ S.L ^ (e - m') → 10 * S.L ^ S.mM < S.L ^ S.mT →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        S.toContSeq.r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]
          (q : (WalkBridge.toScales S hM hR).Idx), (WalkBridge.toDomains S hM hR).InD q →
        ∀ (U : Config N (SequenceAverages.N0 S)) {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ →
          864 * (S.L : ℝ) ^ 6 * (α + α₁) ≤ 1 → 486 * (S.L : ℝ) ^ 6 * (α + α₁) ≤ a →
          smallCfg G q.1 (enl q 9) U α α₁ →
          ∃ V : Config N (SequenceAverages.N0 S),
            (∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
              x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → V μ x = U μ x) ∧
            RetainedScalarWalkData S hM hR hme heM hD V (18 * (S.L : ℝ) ^ 2 * (0 + 27 * (S.L : ℝ) ^ 4 * (α + α₁))) ∧
            ∀ y : Bp S, VectorBlockTransports S V y 2

/-- The body of the statement of `c2Small_of` after its constants. -/
def C2Body {G : GaugeGroup N} (hG : G.LieInput) (h : ℕ) (c K : ℝ) : Prop :=
  ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) → C2Small G S c K

/-- The body of the statement of `qgood1_small` after its constants. -/
def QGBody {G : GaugeGroup N} (hG : G.LieInput) (h : ℕ) (c : ℝ) : Prop :=
  ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) → ∀ (n : ℕ), n ≤ S.k →
      ∀ {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → n ≤ j + 1 →
      SmallWith G S j Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q →
        blockN S n (y + unit _ μ) ⊆ Q → SFCov.QGood1 (hS S) S.mT S.k U n μ y

/-- The body of the statement of `hQ_of_walkConfig` after its constants. -/
def Q5Body {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ) (a : ℝ) : Prop :=
  ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)],
      ∀ aw : ℝ, aw ≤ a → ∀ U : Config N (SequenceAverages.N0 S), WalkConfig G S ΩD aw U →
        ∀ (x : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
          Qseq S (fun _ => True) logM U (piF1 hG (S.ef ⁻¹' ΩD) x) c ∈ G.lieC

/-- The body of the statement of `BlockInverseWalksStatementT3` after its constants. -/
def BIWBody {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (β ccube aw δ₀ : ℝ) (m₀ e₀ mw : ℕ) (Mst cE γb θΓ Cent : ℝ) : Prop :=
  ∀ S : SeqDom, ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    WalkSetting R₀ m₀ e₀ mw Mst S e m' →
  ∀ (RX RW : ℕ), 32 * S.L ≤ RX → ∀ (hRXW : RX ≤ RW), 27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
  let 𝔔u := Qu (hM := hM) (hR := hR) G ccube
  let 𝔔 := QY (hM := hM) (hR := hR) G ccube cE RX
  let D := S.ef ⁻¹' ΩD
  let δY := δ₀ / 16
  let Mw : ℝ := (S.L : ℝ) ^ S.mM
  ∀ (CY : ℝ) {I : Type} (ωY : I → RWalk hD RW) (bY : I → ℝ)
    (KY : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)), 0 ≤ CY →
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔u CY 2 δY ωY bY KY →
    (∀ ι, ∀ c ∈ (ωY ι).cubes, c.2 ≤ 2) → (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY ι Φ = KY ι Φ') →
    (∀ Φ : Quad S N, Admissible hD RW 𝔔u Set.univ Φ → WalkConfig G S ΩD aw Φ.U →
      IsWalkExpansion KY Φ (yop S hG D Φ.U)) →
    4 * (S.toContSeq).c1 (1 / 2) (δY / 2) * (Real.sqrt N * ((S.L : ℝ) ^ 7 * (countND RW * CY *
      Real.exp (-(8 * δY * Mw))))) ≤ γb / 8 →
  -- `𝔔_Y` is a family of local domains
  IsLocalDomains G 𝔔 ∧
  -- (i)
  (∀ q Φ, (toDomainsDirichlet S hM hR hD).InD q → Admissible hD RW 𝔔 (enl q (RX + 9)) Φ →
    let T := sBonds (sq0 (ΩD := ΩD) q)
    IsUnit (Fsh hD RW hG γb KY ωY q Φ + compRestr T) ∧
    (Fsh hD RW hG γb KY ωY q Φ).comp (Γsh hD RW hG γb KY ωY q Φ) = restrBonds T ∧
    (Γsh hD RW hG γb KY ωY q Φ).comp (Fsh hD RW hG γb KY ωY q Φ) = restrBonds T ∧
    (Γsh hD RW hG γb KY ωY q Φ).comp (restrBonds T) = Γsh hD RW hG γb KY ωY q Φ ∧
    (restrBonds T).comp (Γsh hD RW hG γb KY ωY q Φ) = Γsh hD RW hG γb KY ωY q Φ ∧
    ∀ (c c' : LBond S), c ∈ T → c' ∈ T → ∀ Z : Mat, ‖entry (Γsh hD RW hG γb KY ωY q Φ) c c' Z‖ ≤
      Real.sqrt N * ((c.ac ^ 3)⁻¹ * c'.ac) *
        (2 / γb * Real.exp (-(θΓ * dB S (layerInitialCenter c) (layerInitialCenter c')))) * ‖Z‖) ∧
  -- (ii)
  (∀ ω₁ : DCube hD → RWalk hD RW, (∀ q, (ω₁ q).cubes = [(q.1, RX)]) →
    let hbar := fun (q : Cube S hM hR) (c : LBond S) => hWDir S hM hR hD q (cm c)
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (8 * Cent) (-2) θΓ ω₁ (fun _ => 8 * Cent)
        (fun q Φ => (hMul (hbar q.1)).comp ((Γsh hD RW hG γb KY ωY q.1 Φ).comp (hMul (hbar q.1)))) ∧
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (8 * Cent) (-2) θΓ ω₁ (fun _ => 8 * Cent)
        (fun q Φ => (Γsh hD RW hG γb KY ωY q.1 Φ).comp (hMul (hbar q.1)))) ∧
  -- (iv)
  ((S.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 S.L RW *
      (8 * (S.toContSeq).c1 (1 / 4) θΓ * (S.L : ℝ) ^ (2 : ℤ).natAbs * countN2 S.L RW * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (S.L : ℝ) ^ 2) * (Cpu S.L * (S.L : ℝ) ^ 2) * S.L *
        ((δY * Mw)⁻¹ + Real.exp (-(8 * δY * Mw)))) ≤ 1 / 2 →
    ∃ b : biIdx hD hRXW ωY → ℝ,
      (∀ j, ∀ c ∈ ((biPW hD hRXW ωY) j).cubes, c.2 ≤ 2 ∨ c.2 = RX) ∧ (∀ j (Φ Φ' : Quad S N), Φ.U = Φ'.U → (biPK hG hD hRXW γb KY ωY) j Φ = (biPK hG hD hRXW γb KY ωY) j Φ') ∧
      (∀ j Φ (f : LBond S → Mat) (c : LBond S), cm c ∉ enl ((biPW hD hRXW ωY) j).first.1 0 → (biPK hG hD hRXW γb KY ωY) j Φ f c = 0) ∧
      (∀ j, ((biPW hD hRXW ωY) j).first.2 = RX) ∧
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (8 * Cent * (1 + (S.toContSeq).c1 (1 / 4) (θΓ / 4))) (-2)
        (θΓ / 8) (biPW hD hRXW ωY) b (biPK hG hD hRXW γb KY ωY) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → WalkConfig G S ΩD aw Φ.U →
        ∃ Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat),
          IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (yop S hG D Φ.U + zsum hG γb hD) Inv ∧ IsWalkExpansion (biPK hG hD hRXW γb KY ωY) Φ Inv)

/-- The body of the statement of `VertexWalksStatementT` after its constants. -/
def VWBody {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (β : ℝ) (RW : ℕ) (hRW : 2 ≤ RW) (m₀ e₀ mw : ℕ) (aw ccube δ₀ : ℝ) (mM : ℕ) (Cvx : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ →
  ∀ S : SeqDom, S.L = R₀.L → S.mM = mM → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
  let 𝔔 := QvT (hM := hM) (hR := hR) (N := N) G ccube γ β
  let D := S.ef ⁻¹' ΩD
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD aw Φ.U ∧
    (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
  let F1 := Form1 N (SequenceAverages.N0 S)
  let E3 := Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
  let RDs := fun Φ : Quad S N => LinearMap.toContinuousLinearMap
    (SFBounds.RsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U 1 D ∘ₗ Ds1L (aC S) Φ.U)
  let lam := fun Φ : Quad S N => LinearMap.toContinuousLinearMap (lamD hG D Φ)
  IsLocalDomains G 𝔔 ∧
  -- (i)
  (∃ b : vwTRI hD RW hRW → ℝ,
    IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 Cvx 0 (δ₀ / 2 ^ 8) (vwTRW hD RW hRW) b
      (vwTRK hG hme heM hD RW hRW) ∧
    ∀ Φ, good Φ → IsWalkExpansion (vwTRK hG hme heM hD RW hRW) Φ (RDs Φ)) ∧
  (∃ b : vwTLI hD RW hRW → ℝ,
    IsWalkFamily G (fieldKind1 β) (fieldLapKind β) 𝔔 Cvx 1 (δ₀ / 2 ^ 9) (vwTLW hD RW hRW) b
      (vwTLK hG hme heM hD RW hRW) ∧
    ∀ Φ, good Φ → IsWalkExpansion (vwTLK hG hme heM hD RW hRW) Φ (lam Φ)) ∧
  -- (ii)
  ∃ b : vwTIII hD RW hRW → ℝ,
    let sA := fun (Φ : Quad S N) (A : F1) =>
      ((fun μ ν x => Complex.I • (Φ.K μ ν x * lam Φ A x - lam Φ A x * Φ.K μ ν x) :
          Form2 N (SequenceAverages.N0 S)),
        (vwPsi hG hD Φ A : Form0 N (SequenceAverages.N0 S)), (1 / 2 : ℂ) • vwMt hG hD Φ A)
    IsWalkFamily G (fieldKind1 β) (divKind β) 𝔔 (Cvx * γ) (-1) (δ₀ / 2 ^ 15) (vwTIIW hD RW hRW) b
      (vwTIIK hG hme heM hD RW hRW) ∧
    (∀ Φ, good Φ → ∀ A, HasSum (fun ι => (vwTIIK hG hme heM hD RW hRW) ι Φ A) (sA Φ A)) ∧
    (∀ Φ, good Φ → ∀ A, SequenceOperators.piF1 hG D A = A → fSource Φ.U (sA Φ A) = deltaPiD hG D Φ A) ∧
    ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → Φ.J = Φ'.J → (∀ μ x, Φ.U μ x ∈ G.complexified) →
      (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) →
      (∀ μ ν x, Φ'.K ν μ x = -Φ'.K μ ν x) → Admissible hD RW 𝔔 ((vwTIIW hD RW hRW) ι).X Φ →
      Admissible hD RW 𝔔 ((vwTIIW hD RW hRW) ι).X Φ' → ∀ A, fSource Φ.U ((vwTIIK hG hme heM hD RW hRW) ι Φ A) = fSource Φ.U ((vwTIIK hG hme heM hD RW hRW) ι Φ' A)

/-- The body of the statement of `ScalarWalkExpansionStatementT` after its constants. -/
def SWEBody {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (β : ℝ) (m₀ e₀ mw : ℕ) (aw cw Bw Bw'' Cw δ0 : ℝ) : Prop :=
  ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4) * Cw ≤ (S.L : ℝ) ^ S.mM →
  ∀ (RW : ℕ) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))],
  let 𝔔 := Qw (hM := hM) (hR := hR) (N := N) G cw
  let a0c : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  let Gloc := fun (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) =>
    cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
  let Δ := fun U : Config N (SequenceAverages.N0 S) => DeltaS S.toDomSeq U (SFBounds.Wf S U)
  let Gp := fun U : Config N (SequenceAverages.N0 S) =>
    a0c ^ 2 • cinv (piD (S.ef ⁻¹' ΩD)) (Δ U)
  let J := {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
    List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)}
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD aw Φ.U
  let Mw : ℝ := (S.L : ℝ) ^ S.mM
  -- (i) the walks of `G'`
  (∃ ω : J → RWalk hD RW, (∀ j, (ω j).cubes = (j.1.1 :: j.1.2).map fun q => (q, 0)) ∧
    let K := fun (j : J) (Φ : Quad S N) => LinearMap.toContinuousLinearMap
      (a0c ^ 2 • WalksG.walkTerm (Δ Φ.U) (hCDir (N := N) S hM hR hD) (Gloc Φ.U) j.1.1 j.1.2)
    IsWalkFamily G sourceKind (fieldKind β) 𝔔 (2 * Bw) 1 (δ0 / 2) ω (fun j => Bw * (Cw / Mw) ^ j.1.2.length) K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ (LinearMap.toContinuousLinearMap (Gp Φ.U))) ∧
  -- (ii) the transposed walks
  ∀ μ : Fin 4, ∃ ω : J → RWalk hD RW, (∀ j, (ω j).cubes = ((j.1.1 :: j.1.2).map fun q => (q, 0)).reverse) ∧
    let T := fun (j : J) (Φ : Quad S N) => LinearMap.toContinuousLinearMap
      (a0c • scalarDirichletWalkTLinear hM hR hme heM hD Φ.U j.1.1 j.1.2 * DbwL S Φ.U μ)
    let K := fun (j : J) (Φ : Quad S N) =>
      (0 : (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((T j Φ).prod
          (0 : (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)))
    IsWalkFamily G sourceKind (divKind β) 𝔔 (2 * Bw'') 0 (δ0 / 2) ω (fun j => Bw'' * (Cw / Mw) ^ j.1.2.length) K ∧
    ∀ Φ, good Φ → IsWalkExpansion K Φ
      ((0 : (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap (a0c⁻¹ • Gp Φ.U * DbwL S Φ.U μ)).prod
          (0 : (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S))))

/-- The body of the statement of `ProjectionWalksStatementT` after its constants. -/
def PWBody {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (β : ℝ) (RW : ℕ) (hRW : 2 ≤ RW) (m₀ e₀ mw : ℕ) (au cu CP δ₀ : ℝ) : Prop :=
  ∀ S : SeqDom, S.L = R₀.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
  let 𝔔 := Qu (hM := hM) (hR := hR) (N := N) G cu
  let D := S.ef ⁻¹' ΩD
  let a := PairConcrete.aC S
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD au Φ.U
  let Pop := fun U : Config N (SequenceAverages.N0 S) =>
    SFBounds.PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 D
  (∃ b : ProdIdx (supWalk hD RW) (prodW (walkZ hD RW) (prodW (sbiWT hD RW hRW) (prodW (walkZ hD RW)
      (supWalk hD RW)))) → ℝ,
    IsWalkFamily G sourceKind (fieldKind β) 𝔔 CP (-1) (δ₀ / 2 ^ 6) (pwPW (supWalk hD RW) (sbiWT hD RW hRW)) b
      (pwPK hG (supKG hme heM hD) (sbiKT hG hme heM hD RW hRW)) ∧
    ∀ Φ, good Φ → IsWalkExpansion (pwPK hG (ωG := supWalk hD RW) (ωC := sbiWT hD RW hRW) (supKG hme heM hD)
      (sbiKT hG hme heM hD RW hRW)) Φ (LinearMap.toContinuousLinearMap (Pop Φ.U))) ∧
  ∃ b : ProdIdx (walkZ hD RW) (prodW (pwPW (supWalk hD RW) (sbiWT hD RW hRW)) (walkZ hD RW)) → ℝ,
    IsWalkFamily G (fieldKind1 β) sourceKind1 𝔔 CP (-1) (δ₀ / 2 ^ 8) (pwDW (supWalk hD RW) (sbiWT hD RW hRW)) b
      (pwDK hG (supKG hme heM hD) (sbiKT hG hme heM hD RW hRW)) ∧
    ∀ Φ, good Φ → IsWalkExpansion (pwDK hG (ωG := supWalk hD RW) (ωC := sbiWT hD RW hRW) (supKG hme heM hD)
      (sbiKT hG hme heM hD RW hRW)) Φ
      (LinearMap.toContinuousLinearMap (D0L a Φ.U ∘ₗ Pop Φ.U ∘ₗ Ds1L a Φ.U))

/-- The body of the statement of `DivergenceWalksStatementT'` after its constants. -/
def DWBody {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (β : ℝ) (RW : ℕ) (hRW : 2 ≤ RW) (m₀ e₀ mw : ℕ) (au cu δ₀ : ℝ) (mM : ℕ) (CG : ℝ) : Prop :=
  ∀ S : SeqDom, S.L = R₀.L → S.mM = mM → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
  let 𝔔 := Qu (hM := hM) (hR := hR) (N := N) G cu
  let D := S.ef ⁻¹' ΩD
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD au Φ.U
  let Gv := fun U : Config N (SequenceAverages.N0 S) =>
    SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 D (PairConcrete.aC_ne S)
  ∃ b : dwTI hD RW hRW → ℝ,
    (∀ i, ((dwTW hD RW hRW) i).last.2 = 0) ∧
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CG 1 (δ₀ / 2 ^ 10) (dwTW hD RW hRW) b
      (dwTK hme heM hD G hG RW hRW) ∧
    ∀ Φ, good Φ → IsWalkExpansion (dwTK hme heM hD G hG RW hRW) Φ (LinearMap.toContinuousLinearMap (Gv Φ.U ∘ₗ fSource Φ.U))

/-- The body of the statement of `vector_unit_at_config` after its constants. -/
def VUBody {G : GaugeGroup N} (hG : G.LieInput) (R : SeqDom) (m₀ e₀ m_w : ℕ) (a_w : ℝ) : Prop :=
  ∀ S : SeqDom, S.L = R.L → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → m_w ≤ S.mM →
        21 * R.L ≤ S.L ^ (e - m') →
        (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (_hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
          (U : Config N (SequenceAverages.N0 S)), WalkConfig G S ΩD a_w U →
        (∀ μ x, U μ x ∈ G.complexified) ∧
        IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD))
          (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
            (S.ef ⁻¹' ΩD)
            (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')))

/-- The body of the statement of `good_config` after its constants. -/
def GCBody {G : GaugeGroup N} (hG : G.LieInput) (h₀ L : ℕ) (m0 mw : ℕ) (aw : ℝ) : Prop :=
  ∀ (S : SeqDom), S.L = L → hS S = h₀ → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
        (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM), mw ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e →
        m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
          (U : Config N (SequenceAverages.N0 S)), WalkConfig G S ΩD aw U →
        (∀ μ x, U μ x ∈ G.complexified) ∧
        (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified) ∧
        (∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q),
          let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
          ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T U y x ∈ G.complexified) ∧
        IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq U (Wf S U)))

/-- The body of the statement of `termCT_family` after its constants. -/
def CTBody {G : GaugeGroup N} (hG : G.LieInput) (h : ℕ) (c Cb : ℝ) : Prop :=
  ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 3 ≤ S.R →
      16 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R →
      (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (ω : {q : Cube (walkSeq S n mw hmw hC) hM hR // (toDomainsDirichlet _ hM hR hD).InD q} → RWalk hD RW),
      (∀ q, (ω q).cubes = [(q.1, 0)]) → ∀ {δ : ℝ}, 0 ≤ δ →
      IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔
        (Real.exp (δ * (12 * (S.L : ℝ) ^ 2)) * (N * (1 + 16 * Lr h ^ 3 * Cb))) 0 δ ω
        (fun _ => Real.exp (δ * (12 * (S.L : ℝ) ^ 2)) * (N * (1 + 16 * Lr h ^ 3 * Cb)))
        (fun q Φ => (hMul (hsq hD q.1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)))

/-- The body of the statement of `termCU_family` after its constants. -/
def CUBody {G : GaugeGroup N} (hG : G.LieInput) (h : ℕ) (c Cb : ℝ) : Prop :=
  ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 3 ≤ S.R →
      16 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R →
      (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (ω : {q : Cube (walkSeq S n mw hmw hC) hM hR // (toDomainsDirichlet _ hM hR hD).InD q} → RWalk hD RW),
      (∀ q, (ω q).cubes = [(q.1, 0)]) → ∀ {δ : ℝ}, 0 ≤ δ →
      IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔
        (Real.exp (δ * (12 * (S.L : ℝ) ^ 2)) * (1 + 2 * Lr h ^ 3 * Cb)) 0 δ ω
        (fun _ => Real.exp (δ * (12 * (S.L : ℝ) ^ 2)) * (1 + 2 * Lr h ^ 3 * Cb))
        (fun q Φ => (hMul (hsq hD q.1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)))

/-- The body of the statement of `jterm_unit_inputs` after its constants. -/
def JUBody {G : GaugeGroup N} (hG : G.LieInput) (h : ℕ) (c Cq K : ℝ) : Prop :=
  ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 4 ≤ S.R →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) → ∀ (ω : RWalk hD RW),
      (∀ Φ, Admissible hD RW 𝔔 ω.X Φ → ∀ c' : {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n},
        LayerBump.initialFine (oldSeq S n) (lbc hn c') ∈ enl (S := walkSeq S n mw hmw hC) ω.first.1 0 →
        ‖qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) c'.1‖ ≤ Cq ∧
        ∀ B B' : Form1 N (nn (hS S) S.mT S.k n), ‖Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) B B'
          (RetainedUnit.cm (hS S) S.mT S.k n c'.1) c'.1.1 (hS S)‖ ≤
          K * normC (RetainedUnit.cm (hS S) S.mT S.k n c'.1) (hS S) c'.1.1 B *
            normC (RetainedUnit.cm (hS S) S.mT S.k n c'.1) (hS S) c'.1.1 B') ∧
      (∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) {W : Type} [NormedAddCommGroup W]
        [NormedSpace ℂ W] (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))),
        Admissible hD RW 𝔔 ω.X (Quad.move U v) →
        ∀ c' : {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n},
        LayerBump.initialFine (oldSeq S n) (lbc hn c') ∈ enl (S := walkSeq S n mw hmw hC) ω.first.1 0 →
        AnalyticAt ℂ (fun w => qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) c'.1) 0 ∧
        ∀ B X : Form1 N (nn (hS S) S.mT S.k n), AnalyticAt ℂ (fun w =>
          Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) B X
            (RetainedUnit.cm (hS S) S.mT S.k n c'.1) c'.1.1 (hS S)) 0)

end WalkFamilies
end CoreLean

end
