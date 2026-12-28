module

public import CoreLean.UnitFormWalksTProof
public import CoreLean.UFW2a
public import CoreLean.BIW4

@[expose] public section

/-! # `lem:unit-form-walks` (core l. 10673) on a wide Dirichlet domain `Ω_D`, with the family of `Y` of radii at most `2`

`UnitFormWalksStatementT2`, `unit_form_walks_T2`: `UnitFormWalksStatementT` and its proof with
`lem:block-inverse-walks` in the repaired form `block_inverse_walks_T3` (BIW4; FINDINGS 9 Dec, radius defect: the family
of `Y` of the formalisation has walks of radii at most `2`, `exp(−8δ_YM_w)` in place of `exp(−11δ_YM_w)`). The family of
`Γ_S(𝐔, 0)` has the radii at most `2` or `R_X`; (ii) by `uf_ii'` (radii at most `R_X`). As in BIW4, the number `a_w`
(below a threshold `a⁰`) and the rate `δ₀` (below a threshold `δ_s` depending on `a_w`) are chosen by the caller, so that
the family of `Y` (built at `a_w ≤ a_{w,1}` and `δ₀ ≤ δ₁` from `thm:walk-structure` and `lem:local-units`) fits. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Classical in
/-- **The middle terms of the unit-form family**: `s_{n}² 1_{B_O} 𝒦_ι π 1_{B_O}` for the terms `𝒦_ι` of
`(Y + Σ𝒵)^{-1}` (`biPK`) and `h²_□(ĝ − 1_{B_O})` on the one-cube walks. -/
abbrev ufwKM {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ}
    (hRXW : RX ≤ RW) (γb : ℝ) {J : Type} (ωY : J → RWalk hD RW) (KY : J → Quad (walkSeq S n mw hmw hC) N → (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat)) :
    biIdx hD hRXW ωY ⊕ DCube hD → Quad (walkSeq S n mw hmw hC) N → (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat) :=
  Sum.elim (fun (j : biIdx hD hRXW ωY) (Φ : Quad (walkSeq S n mw hmw hC) N) =>
      ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
        ((biPK hG hD hRXW γb KY ωY j Φ).comp ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n)))))
    (fun (q : DCube hD) (Φ : Quad (walkSeq S n mw hmw hC) N) => (hMul (hsq hD q.1)).comp
      (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) - restrS S n (bO S n)))

/-- The indices of the unit-form family: the linked triples of a one-cube walk, a walk of `𝒦` and a one-cube walk. -/
abbrev ufwIdx {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRXW : RX ≤ RW) {J : Type} (ωY : J → RWalk hD RW) : Type :=
  ProdIdx (walkZ hD RW) (prodW (Sum.elim (biPW hD hRXW ωY) (walkZ hD RW)) (walkZ hD RW))

/-- The walks of the unit-form family. -/
abbrev ufwW {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRXW : RX ≤ RW) {J : Type} (ωY : J → RWalk hD RW) :
    ufwIdx hD hRXW ωY → RWalk hD RW :=
  prodW (walkZ hD RW) (prodW (Sum.elim (biPW hD hRXW ωY) (walkZ hD RW)) (walkZ hD RW))

open Classical in
/-- **The terms of the unit-form family** (`lem:unit-form-walks`(i)): `1_S π 𝒞^T_□ 𝒦_ι 𝒞^U_□' 1_S`. -/
abbrev ufwK {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ}
    (hRXW : RX ≤ RW) (γb : ℝ) {J : Type} (ωY : J → RWalk hD RW) (KY : J → Quad (walkSeq S n mw hmw hC) N → (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat))
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) : ufwIdx hD hRXW ωY → Quad (walkSeq S n mw hmw hC) N → (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat) :=
  fun ι Φ => ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))).comp
    ((((hMul (hsq hD ι.1.1.1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))).comp
      ((ufwKM hG hD hRXW γb ωY KY ι.1.2.1.1 Φ).comp ((hMul (hsq hD ι.1.2.1.2.1)).comp
        (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))).comp (restrS S n Sb))

open Classical in
/-- **`lem:unit-form-walks`** with the radii of the family of `Y` at most `2` (UFW2), (core l. 10673), on a wide Dirichlet domain `Ω_D` (see the module documentation). -/
def UnitFormWalksStatementT2 (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ ccube : ℝ, 0 < ccube → ∀ rM : ℝ, 0 < rM →
  ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aw : ℝ, 0 < aw → aw ≤ a₀ → ∃ δs : ℝ, 0 < δs ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δs →
  ∃ (m₀ e₀ mw : ℕ) (Mst cE γb θΓ Cent cGam CU δU : ℝ), 0 < cE ∧ 0 < γb ∧ 0 < θΓ ∧
    0 < Cent ∧ 0 < cGam ∧ 0 ≤ CU ∧ 0 < δU ∧
  let RX := 50 * R₀.L
  let RW := 200 * R₀.L
  ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 27 ≤ S.R →
  ∀ (mw' : ℕ) (hmw : mw' ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw'),
  let T := walkSeq S n mw' hmw hC
  ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) {e m' : ℕ}, m' + 1 ≤ e → e + 1 ≤ T.mM →
    WalkSetting R₀ m₀ e₀ mw Mst T e m' → 27 * ((20 + 2 * RW) * T.L) ≤ T.R →
  ∀ {ΩD : Set (Tor (ellT T.L T.mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (S.IsWide ΩD)],
  let 𝔔u := Qu (hM := hM) (hR := hR) G ccube
  let 𝔔 := QGam (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam
  let D := T.ef ⁻¹' ΩD
  let δY := δ₀ / 16
  let Mw : ℝ := (T.L : ℝ) ^ T.mM
  ∀ (CY : ℝ) {J : Type} (ωY : J → RWalk hD RW) (bY : J → ℝ)
    (KY : J → Quad T N → (LBond T → Mat) →L[ℂ] (LBond T → Mat)), 0 ≤ CY →
    IsWalkFamily G (dataKind T) (dataKind T) 𝔔u CY 2 δY ωY bY KY →
    (∀ ι, ∀ c ∈ (ωY ι).cubes, c.2 ≤ 2) → (∀ ι (Φ Φ' : Quad T N), Φ.U = Φ'.U → KY ι Φ = KY ι Φ') →
    (∀ Φ : Quad T N, Admissible hD RW 𝔔u Set.univ Φ → WalkConfig G T ΩD aw Φ.U →
      IsWalkExpansion KY Φ (yop T hG D Φ.U)) →
    4 * (T.toContSeq).c1 (1 / 2) (δY / 2) * (Real.sqrt N * ((T.L : ℝ) ^ 7 * (countND RW * CY *
      Real.exp (-(8 * δY * Mw))))) ≤ γb / 8 →
    (T.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 T.L RW *
      (8 * (T.toContSeq).c1 (1 / 4) θΓ * (T.L : ℝ) ^ (2 : ℤ).natAbs * countN2 T.L RW * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (T.L : ℝ) ^ 2) * (Cpu T.L * (T.L : ℝ) ^ 2) * T.L *
        ((δY * Mw)⁻¹ + Real.exp (-(8 * δY * Mw)))) ≤ 1 / 2 →
  ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
  let E := LBond T → Mat
  let R := restrS S n Sb
  let good := fun Φ : Quad T N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G T ΩD aw Φ.U
  let goodσ := fun (Φ : Quad T N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) =>
    σ.Vref = RetainedUnit.Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧
      (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)
  let KΓ := RW - 20 * T.L
  -- the family: the products `𝒞^T_□·𝒦_ι·𝒞^U_□'` along the linked triples, `𝒦 = (Y + Σ𝒵)^{-1} ∪ (ĝ − 1)`
  let hRXW : RX ≤ RW := by show 50 * R₀.L ≤ 200 * R₀.L; omega
  let I := ufwIdx hD hRXW ωY
  let ω := ufwW hD hRXW ωY
  let K := ufwK hG hD hRXW γb ωY KY Sb
  ∃ b : I → ℝ,
    IsLocalDomains G 𝔔 ∧
    -- (i)
    IsWalkFamily G (dataKind T) (dataKind T) 𝔔 CU 0 δU ω b K ∧
    (∀ ι (Φ Φ' : Quad T N), Φ.U = Φ'.U → K ι Φ = K ι Φ') ∧
    (∀ ι, ∀ c ∈ (ω ι).cubes, c.2 ≤ 2 ∨ c.2 = RX) ∧
    (∀ ι Φ, R.comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp R = K ι Φ) ∧
    (∀ ι Φ, (projD hG T).comp (K ι Φ) = K ι Φ) ∧
    (∀ Φ, good Φ → (∃ σ, goodσ Φ σ) ∧
      ∀ σ, goodσ Φ σ → IsWalkExpansion K Φ (GammaS hG S n ΩD Φ.U 0 σ Sb)) ∧
    (∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c c' Z,
      ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(δU * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) ∧
    -- (ii)
    ∀ q : Cube T hM hR, (toDomainsDirichlet T hM hR hD).InD q → (q.1 : ℕ) = n →
      let Sq := {c : LBond T | (∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1) ∧
        cm c ∈ enl q 0}
      let Iq := {ι : I | (ω ι).X ⊆ enl q KΓ}
      ∀ x : ℝ, 0 ≤ x →
      let F := fun Φ : Quad T N => (restrBonds Sq).comp
        (((x : ℂ) • ContinuousLinearMap.id ℂ E + ∑' ι : Iq, K ι.1 Φ).comp (restrBonds Sq))
      (∀ Φ, Admissible hD RW 𝔔 (enl q KΓ) Φ → Summable fun ι : Iq => K ι.1 Φ) ∧
      (∀ Φ Φ', Φ.EqOn Φ' (enl q KΓ) → F Φ = F Φ') ∧
      (∀ (U : Config N (SequenceAverages.N0 T))
          (v : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
            Form1 N (SequenceAverages.N0 T))
          {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
          (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) ×
            Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T))),
        (∀ w, LieCQuad G (v + φ w)) → Admissible hD RW 𝔔 (enl q KΓ) (Quad.move U v) →
        AnalyticAt ℂ (fun w => F (Quad.move U (v + φ w))) 0) ∧
      (∀ Φ (u : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.complexified) →
        Admissible hD RW 𝔔 (enl q KΓ) Φ →
        Admissible hD RW 𝔔 (enl q KΓ) (Φ.gauge u) → ∀ f,
          F (Φ.gauge u) ((dataKind T).act u f) = (dataKind T).act u (F Φ f)) ∧
      (Sq.Nonempty → ∀ ι, ι ∉ Iq → ∀ Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ c ∈ Sq, ∀ c' ∈ Sq, ∀ Z,
        ‖entry (K ι Φ) c c' Z‖ ≤ b ι * Real.exp (-(11 * δU * Mw)) *
          Real.exp (-(δU / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖) ∧
      ∀ Φ, good Φ → ∀ σ, goodσ Φ σ →
        let Aq := (restrBonds Sq).comp (((x : ℂ) • R + GammaS hG S n ΩD Φ.U 0 σ Sb).comp (restrBonds Sq))
        ∀ c ∈ Sq, ∀ c' ∈ Sq, ∀ Z, ‖entry Aq c c' Z - entry (F Φ) c c' Z‖ ≤
          countND RW * CU * Real.exp (-(11 * δU * Mw)) * Real.exp (-(δU / 2 * T.dF (cm c) (cm c'))) * ‖Z‖


open Classical in
/-- **`lem:unit-form-walks`** (core l. 10673), on a wide Dirichlet domain `Ω_D`. -/
theorem unit_form_walks_T2 {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) : UnitFormWalksStatementT2 G hG := by
  intro R₀ hL28 β hβ hβ1 ccube hccube rM hrM
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hLh : R₀.L = 2 * hS R₀ + 1 := L_eq R₀
  have hh : 1 ≤ hS R₀ := by omega
  have h28 : 28 ≤ 2 * hS R₀ + 1 := by omega
  obtain ⟨cU, CbU, hcU, hCbU, hFU⟩ := termCU_family G hGc hN (hS R₀) hh h28
  obtain ⟨cT, CbT, hcT, hCbT, hFT⟩ := termCT_family G hGc hN (hS R₀) hh h28
  obtain ⟨cK, CbK, hcK, hCbK, hFK⟩ := termKU_family G hGc hN (hS R₀) hh h28
  obtain ⟨cS, hcS, hSet⟩ := setting_exists G hGc hN (hS R₀) hh hrM
  obtain ⟨a, ha, hQa⟩ := hQ_of_walkConfig hG hGc hconn R₀.L R₀.three_le_L
  refine ⟨a, ha, fun aw haw0 hawa => ?_⟩
  obtain ⟨δs, hδs, hBIW3⟩ := block_inverse_walks_T3 hG hGc hconn R₀ hL28 β hβ hβ1 ccube hccube aw haw0
  refine ⟨δs, hδs, fun δ₀ hδ₀ hδ₀s => ?_⟩
  obtain ⟨m₀, e₀, mw, Mst, cE, γb, θΓ, Cent, hcE, hγb, -, hθΓ, -, hCent, hBIW⟩ := hBIW3 δ₀ hδ₀ hδ₀s
  -- the numbers
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  set δ : ℝ := θΓ / 8 with hδdef
  have hδ : 0 < δ := by positivity
  set E12 : ℝ := Real.exp (δ * (12 * (R₀.L : ℝ) ^ 2)) with hE12
  set BT : ℝ := E12 * (N * (1 + 16 * Lr (hS R₀) ^ 3 * CbT)) with hBT
  set BK : ℝ := E12 * (N * (8 * (Fintype.card (BlockPaths.Pts (hS R₀)) : ℝ) * CbK ^ 2) + 1) with hBK
  set BU : ℝ := E12 * (1 + 2 * Lr (hS R₀) ^ 3 * CbU) with hBU
  set BI : ℝ := 8 * Cent * (1 + (R₀.toContSeq).c1 (1 / 4) (θΓ / 4)) with hBI
  set N2 : ℝ := countN2 R₀.L (200 * R₀.L) with hN2
  set CU : ℝ := (2 + Real.sqrt N) * 1 * ((R₀.toContSeq).c1 (1 / 4) (δ / 2) * N2 * BT *
    ((R₀.toContSeq).c1 (1 / 4) δ * N2 * ((R₀.L : ℝ) ^ 2 * (2 + Real.sqrt N) * BI + BK) * BU)) with hCU
  set cGam : ℝ := min (min cU (min cT cK)) (min cS (1 / 256)) with hcGam
  set Mst' : ℝ := max Mst ((R₀.toContSeq).r1 (1 / 4) (δ / 2)) with hMst'
  have hLr := Lr_pos (hS R₀)
  have hCU0 : 0 ≤ CU := by
    have h1 := c1_pos R₀ (α := 1 / 4) (δ := δ / 2) (by norm_num) (by positivity)
    have h2 := c1_pos R₀ (α := 1 / 4) (δ := δ) (by norm_num) hδ
    have h3 := c1_pos R₀ (α := 1 / 4) (δ := θΓ / 4) (by norm_num) (by positivity)
    have hN20 : 0 ≤ N2 := by rw [hN2]; unfold countN2; positivity
    have hBT0 : 0 ≤ BT := by positivity
    have hBK0 : 0 ≤ BK := by positivity
    have hBU0 : 0 ≤ BU := by positivity
    have hBI0 : 0 ≤ BI := by positivity
    positivity
  have hcGam : 0 < cGam := lt_min (lt_min hcU (lt_min hcT hcK)) (lt_min hcS (by norm_num))
  refine ⟨m₀, e₀, mw, Mst', cE, γb, θΓ, Cent, cGam, CU, δ / 2 / 2, hcE, hγb, hθΓ, hCent, hcGam,
    hCU0, by positivity, ?_⟩
  intro RX RW S n hSL hn hR12 mw' hmw hC T hM hR e m' hme heM hWS hsep ΩD hD hWD 𝔔u 𝔔 D δY Mw CY J ωY bY KY hCY hY hrad
    hind hexpY hsmallE hsmall Sb hSb E R good goodσ KΓ hRXW₀ I ω K
  -- the walk setting
  obtain ⟨hTL, h10, he2, hm0, he0, hmwT, h21, hlevT, hRM21, hMstT⟩ := hWS
  have hWS₀ : WalkSetting R₀ m₀ e₀ mw Mst T e m' :=
    ⟨hTL, h10, he2, hm0, he0, hmwT, h21, hlevT, hRM21, (le_max_left _ _).trans hMstT⟩
  have hTS : T.L = S.L := rfl
  have hTm : T.mM = mw' := rfl
  have hSh : hS S = hS R₀ := by
    show (S.L - 1) / 2 = (R₀.L - 1) / 2
    rw [hSL]
  have hTLr : (T.L : ℝ) = R₀.L := by exact_mod_cast hTL
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hMw1 : (1 : ℝ) ≤ (T.L : ℝ) ^ T.mM := one_le_pow₀ hL1
  have hRMe : ((T.R * T.L ^ T.mM : ℕ) : ℝ) = (T.R : ℝ) * (T.L : ℝ) ^ T.mM := by push_cast; ring
  have hMwRM : (T.L : ℝ) ^ T.mM ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    rw [hRMe]
    have hR1 : (1 : ℝ) ≤ T.R := by exact_mod_cast T.one_le_R
    have := mul_le_mul_of_nonneg_right hR1 (by positivity : (0 : ℝ) ≤ (T.L : ℝ) ^ T.mM)
    linarith only [this]
  have hRMT : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    have h1 : (T.L : ℝ) * 1 ≤ (T.L : ℝ) * (T.L : ℝ) ^ T.mM :=
      mul_le_mul_of_nonneg_left hMw1 (by positivity)
    linarith only [h1, hRM21, hL1]
  have hRM1 : T.L ≤ T.R * T.L ^ T.mM := L_le_RM hR
  have h20 : 20 * T.L ≤ (20 + 2 * RW) * T.L := Nat.mul_le_mul_right _ (by omega)
  have hRL : 16 * T.L ≤ T.R := by omega
  have hR2 : 2 * S.L ≤ T.R := by omega
  have hR3 : 3 ≤ S.R := by have := S.three_le_L; omega
  have hR4 : 4 ≤ S.R := by have := S.three_le_L; omega
  have h28T : 28 ≤ T.L := hTL ▸ hL28
  have hML : S.L ^ 3 ≤ S.L ^ mw' := Nat.pow_le_pow_right S.Lpos (by omega)
  have hr1 : (T.toContSeq).r1 (1 / 4) δ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    rw [CoreLean.SFBounds.r1_congr hTL]
    exact ((r1_anti R₀ (by norm_num) (by positivity) (half_le_self hδ.le)).trans (le_max_right _ _)).trans
      (hMstT.trans hMwRM)
  have hr2 : (T.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    rw [CoreLean.SFBounds.r1_congr hTL]
    exact (le_max_right _ _).trans (hMstT.trans hMwRM)
  -- `lem:block-inverse-walks` at the walk sequence
  have hRX : 32 * T.L ≤ RX := by show 32 * T.L ≤ 50 * R₀.L; omega
  have hRXW : RX ≤ RW := by show 50 * R₀.L ≤ 200 * R₀.L; omega
  obtain ⟨hlocY, -, -, hiv⟩ := hBIW T hM hR hme heM hWS₀ RX RW hRX hRXW hsep hD CY ωY bY KY hCY hY hrad hind hexpY
    hsmallE
  obtain ⟨bI, hradI, hindI, -, -, hKI, hInvE⟩ := hiv hsmall
  -- the local domains `𝔔_Γ`
  have h𝔔loc : IsLocalDomains G 𝔔 := qGam_localDomains hG ((min_le_right _ _).trans (min_le_right _ _)) RX hlocY
  have h𝔔Y : ∀ q r, 𝔔 q r ⊆ QY (hM := hM) (hR := hR) G ccube cE RX q r := qGam_sub_QY G ccube cE RX cGam
  have h𝔔s : ∀ {c : ℝ}, cGam ≤ c → ∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q := fun hc q Φ hΦ =>
    qSmall_mono_c hc (qGam_zero_sub G ccube cE RX cGam q hΦ)
  have hcU' : cGam ≤ cU := (min_le_left _ _).trans (min_le_left _ _)
  have hcT' : cGam ≤ cT := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcK' : cGam ≤ cK := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcS' : cGam ≤ cS := (min_le_right _ _).trans (min_le_left _ _)
  -- the one-cube families
  let ω1 : DCube hD → RWalk hD RW := fun q => walk1 hD RW q.1 q.2 0 (Nat.zero_le _)
  have hω1 : ∀ q, (ω1 q).cubes = [(q.1, 0)] := fun q => rfl
  have hSLr : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hFT' := hFT S hSh hn mw' hmw hC hD hlevT hR2 hRMT hML hR3 hRL hRM1 𝔔 (h𝔔s hcT') ω1 hω1 (δ := δ) hδ.le
  have hFK' := hFK S hSh hn mw' hmw hC hD hlevT hR2 hRMT hML hR3 hRL hRM1 𝔔 (h𝔔s hcK') ω1 hω1 (δ := δ) hδ.le
  have hFU' := hFU S hSh hn mw' hmw hC hD hlevT hR2 hRMT hML hR3 hRL hRM1 𝔔 (h𝔔s hcU') ω1 hω1 (δ := δ) hδ.le
  rw [hSLr] at hFT' hFK' hFU'
  -- the family of `(Y + Σ𝒵)^{-1}` on `𝔔_Γ`
  have hKI' := hKI.mono h𝔔Y
  rw [CoreLean.SFBounds.c1_congr hTL] at hKI'
  -- the family of `Γ_S(𝐔, 0)`
  obtain ⟨bg, hcub, hfam, hexpG⟩ := gamma_family hG S hn mw' hmw hC hD h28T hsep hRMT hRM1
    hδ hr1 hr2 (stepIn_walk hmw hC hn hR) Sb hFT' hFK' hFU' hKI'
  let fT := fun ι : I => ι.1.1
  let fM := fun ι : I => ι.1.2.1.1
  let fU := fun ι : I => ι.1.2.1.2
  -- the constant `C_U`
  have hfamU := hfam.mono_const (B' := CU) (le_of_eq (by rw [CoreLean.SFBounds.c1_congr hTL, CoreLean.SFBounds.c1_congr hTL, hTL, hSLr]))
  -- the radii `0` and `R_X`
  have hradg : ∀ ι, ∀ c ∈ (ω ι).cubes, c.2 ≤ 2 ∨ c.2 = RX := by
    intro ι c hc
    change c ∈ (prodW ω1 (prodW (Sum.elim (biPW hD hRXW ωY) ω1) ω1) ι).cubes at hc
    rw [hcub ι] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact Or.inl (by rw [List.mem_singleton.mp hc]; omega)
    · rcases List.mem_append.mp hc with hc | hc
      · rcases hfm : ι.1.2.1.1 with j | q
        · simp only [hfm, Sum.elim_inl] at hc
          exact hradI j c hc
        · simp only [hfm, Sum.elim_inr] at hc
          exact Or.inl (by rw [List.mem_singleton.mp hc]; omega)
      · exact Or.inl (by rw [List.mem_singleton.mp hc]; omega)
  -- the expansion of `Γ_S(𝐔, 0)` at the pairs of (i)
  have h21T : 21 * T.L ≤ T.R := by omega
  have hexpΓ : ∀ Φ, good Φ → ∀ σ, goodσ Φ σ →
      IsWalkExpansion (fun (ι : I) (Φ' : Quad T N) =>
        ((restrS S n Sb).comp (projD hG (walkSeq S n mw' hmw hC))).comp
          ((((hMul (hsq hD (fT ι).1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))).comp
            ((Sum.elim (fun (j : biIdx hD hRXW ωY) (Φ : Quad T N) =>
                ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
                  ((biPK hG hD hRXW γb KY ωY j Φ).comp ((projD hG (walkSeq S n mw' hmw hC)).comp (restrS S n (bO S n)))))
              (fun (q : DCube hD) (Φ : Quad T N) => (hMul (hsq hD q.1)).comp
                (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) - restrS S n (bO S n))) (fM ι) Φ').comp
              ((hMul (hsq hD (fU ι).1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))))).comp
            (restrS S n Sb))) Φ (GammaS hG S n ΩD Φ.U 0 σ Sb) := by
    intro Φ hgood σ hσ
    obtain ⟨hΦ, hWC⟩ := hgood
    obtain ⟨hV, hcs, hbs⟩ := hσ
    obtain ⟨Inv, i2, iexp⟩ := hInvE Φ (fun q r hq hr hsub => h𝔔Y q r (hΦ q r hq hr hsub)) hWC
    have hQ := hQa T hTL h21T hlevT aw hawa Φ.U hWC
    obtain ⟨hc, hbs'⟩ := setting_hyps hcs hbs
    exact hexpG γb Φ hΦ Inv i2 iexp hQ σ hV hc hbs' hSb
  have hδU : 0 < δ / 2 / 2 := by positivity
  have hKΓ : 11 * T.L + 2 * (RX + 10) ≤ KΓ := by
    show 11 * T.L + 2 * (50 * R₀.L + 10) ≤ 200 * R₀.L - 20 * T.L
    omega
  obtain ⟨hindK, hRK, hπK⟩ := uf_props hG S mw' hmw hC hD Sb (biPK hG hD hRXW γb KY ωY) hindI fT fM fU
  refine ⟨bg, h𝔔loc, hfamU, hindK, hradg, hRK, hπK, fun Φ hgood => ⟨?_, hexpΓ Φ hgood⟩,
    fun ι Φ hΦ c c' Z => ?_, fun q hq hqn => ?_⟩
  · -- the setting exists
    exact hSet S hSh hn mw' hmw hC hD hlevT hR2 hRMT hML hR3 𝔔 (h𝔔s hcS') Φ hgood.1
  · -- the entries
    have h1 := entry_le_of_family hRM1 hfamU ι Φ hΦ c c' Z
    rwa [zpow_zero, mul_one] at h1
  · -- (ii)
    intro Sq Iq x hx F
    have hradg' : ∀ ι, ∀ c ∈ (ω ι).cubes, c.2 ≤ RX := fun ι c hc => by
      rcases hradg ι c hc with h | h
      · show c.2 ≤ 50 * R₀.L
        omega
      · exact h.le
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := uf_ii' S mw' hmw hC hD hsep hKΓ h𝔔loc hδU hfamU hradg' Sb q hq hqn x
    exact ⟨u1, u2, u3, u4, u5, fun Φ hgood σ hσ => u6 Φ hgood.1 _ (hexpΓ Φ hgood σ hσ)⟩

end WalkFamilies
end CoreLean

end
