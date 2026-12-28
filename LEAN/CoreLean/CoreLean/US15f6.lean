module

public import CoreLean.US15e2

@[expose] public section

/-! # `lem:unit-second-entry` (core l. 10780) on a wide Dirichlet domain `Ω_D`: the statement and its proof

`UnitSecondEntryStatementT'` is `UnitSecondEntryStatementT` with the constants `C^U_inv`, `θ_U`, `γ_r` of
`lem:unit-inverse-walks`(iv) quantified before the thresholds on `m_M` (FINDINGS 9 Dec 2026: part (iii) needs `m_M` large
for the rate `θ_U/8`), and its body written as `USEBody`.

`unit_second_entry_T'`: the numbers of the lemmata of the proof (`thm:walk-structure` at `R_W = 2`, `lem:landau-walks`,
`lem:local-units`, the frames, `𝖢^{(2)}`, the cones, `Q` in `𝔤^c`, `lem:block-inverse-walks` at `(c⁰_cube, a⁰_w)`,
`lem:vertex-walks`, `lem:scalar-walk-expansion`, `lem:projection-walks`, `lem:divergence-walks`, `lem:vector-unit`, the
configurations of `thm:walks`, the one-cube families of `𝒞^T_□`, `𝒞^U_□` and the unit-map inputs); `c⁰_cube`, `a⁰_w`,
`c⁰_E`, `c⁰_Γ` their minima; the rate `δ_u` below all rates of the inputs; the thresholds on `m_M` by `largeFor_thr`,
`mM_thr`; `C_I = X_O + X_O' + 2B_w + B_F + Ĉ` and `γ_U = (1 + 2Y₀ + 2XK_π + 2Y)^{-1}` on `R₀` (`useΘ`, `useXO`, `useĈ`,
`useY`); then `use_seq` on each walk sequence.
* `UnitSecondEntryStatementT'`, `unit_second_entry_T'`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge SmallFieldBlocks
  PairConcrete SmallFieldDecay

variable {N : ℕ} [NeZero N]

/-- The radius `R_W = 200 L` of the proof of `lem:unit-second-entry` is at least `2` (a named proof, so that the
statements carry a constant and not a proof term of `omega`). -/
theorem two_le_200L (R₀ : SeqDom) : 2 ≤ 200 * R₀.L := by
  have := R₀.Lpos
  omega

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The continuous linear map of a linear map between finite-dimensional normed spaces, with the normed structures of
its arguments (the wrapper of the statement of `lem:local-units`). -/
abbrev clmLU {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (f : X →ₗ[ℂ] Y) : X →L[ℂ] Y :=
  LinearMap.toContinuousLinearMap f

/-- `Qh²_□` of `lem:local-units`(ii), on the one-cube walks. -/
abbrev uaKQ {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] : DCube hD → Quad (walkSeq S n mw hmw hC) N → Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat) :=
  fun q Φ => clmLU (Qseq (walkSeq S n mw hmw hC) (fun _ => True)
    (fun W => LogM (W : Mat)) Φ.U ∘ₗ HL (fun x => hWDir (walkSeq S n mw hmw hC) hM hR hD q.1 x ^ 2))

/-- `Q^*h̄²_□` of `lem:local-units`(ii), on the one-cube walks. -/
abbrev uaKQs {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] : DCube hD → Quad (walkSeq S n mw hmw hC) N → (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) :=
  fun q Φ => clmLU (QseqStar (walkSeq S n mw hmw hC) (fun _ => True)
    (fun W => LogM (W : Mat)) Φ.U ∘ₗ mulW (fun c => (((hWDir (walkSeq S n mw hmw hC) hM hR hD q.1
      (BlockFormDirichlet.LayerBump.initialFine (walkSeq S n mw hmw hC) c)) ^ 2 : ℝ) : ℂ)))

/-- `Dh²_□` of `lem:local-units`(ii), on the one-cube walks. -/
abbrev uaKD {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] : DCube hD → Quad (walkSeq S n mw hmw hC) N → (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) :=
  fun q Φ => clmLU (D0L (PairConcrete.aC (walkSeq S n mw hmw hC)) Φ.U ∘ₗ
    hmulL (fun x => hWDir (walkSeq S n mw hmw hC) hM hR hD q.1 x ^ 2))

/-- The walks of the family of `𝒫` of `lem:landau-walks`(ii) (the products through `G`). -/
abbrev uaωPd {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW2 : 2 ≤ RW) :=
  lwJPW (dwTW hD RW hRW2) (vwTIIW hD RW hRW2) (gwsW hD RW hRW2)

/-- The terms of the family of `𝒫` of `lem:landau-walks`(ii). -/
abbrev uaKPd {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw hmw hC).mM) (RW : ℕ) (hRW2 : 2 ≤ RW) :=
  lwKP (ωW' := dwTW hD RW hRW2) (ωV := vwTIIW hD RW hRW2) (ωF := gwsW hD RW hRW2) (dwTK hme heM hD G hG RW hRW2)
    (vwTIIK hG hme heM hD RW hRW2) (gwsK hme heM hD G hG RW hRW2)

/-- The walks of the family of `𝒲` of `lem:landau-walks`(ii) (`𝔰 ↦ Gf_𝔰` and the products through it). -/
abbrev uaωW {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW2 : 2 ≤ RW) :=
  Sum.elim (dwTW hD RW hRW2) (lwJPW (dwTW hD RW hRW2) (vwTIIW hD RW hRW2) (dwTW hD RW hRW2))

/-- The terms of the family of `𝒲` of `lem:landau-walks`(ii). -/
abbrev uaKW {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw hmw hC).mM) (RW : ℕ) (hRW2 : 2 ≤ RW) :=
  lwKU (ωW' := dwTW hD RW hRW2) (ωV := vwTIIW hD RW hRW2) (ωF := dwTW hD RW hRW2) (dwTK hme heM hD G hG RW hRW2)
    (vwTIIK hG hme heM hD RW hRW2) (dwTK hme heM hD G hG RW hRW2)

/-- The transposed walk terms `W^T_ω` of `lem:scalar-walk-expansion`(ii). -/
abbrev uaW3 {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw hmw hC).mM) : SupIdx hD → Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → Module.End ℂ (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → Mat) :=
  fun j U => scalarDirichletWalkTLinear hM hR hme heM hD U j.1.1 j.1.2

/-- The terms of the family of `P` of `lem:projection-walks`. -/
abbrev uaKPP {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)] {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw hmw hC).mM) (RW : ℕ) (hRW2 : 2 ≤ RW) :=
  pwPK hG (ωG := supWalk hD RW) (ωC := sbiWT hD RW hRW2) (supKG hme heM hD) (sbiKT hG hme heM hD RW hRW2)

open Classical in
/-- **`USEBody` on the families of the lemmata of the proof**: the local factors `Qh²_□`, `Q^*h̄²_□`, `D h²_□` of
`lem:local-units`(ii) on the one-cube walks, `G` of `thm:walk-structure` at `R_W = 2`, the families of
`lem:landau-walks`(i), (ii), `Λ` of `lem:vertex-walks`, the reversed walks of `lem:scalar-walk-expansion`(ii) with the
terms `W^T_ω`, `P` of `lem:projection-walks`, `𝔰 ↦ Gf_𝔰` of `lem:divergence-walks`, and the one-cube walks of
`𝒞^T_□`, `𝒞^U_□`. -/
def USEAt {S : SeqDom} {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw hmw hC).mM) (RW RX : ℕ) (hRW2 : 2 ≤ RW)
    (hRXW : RX ≤ RW) (ccube cE cGam cGam' γ β aw rM γr CinvU θU CI δI : ℝ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (γb : ℝ) : Prop :=
  USEBody mw hmw hC hG hD RW RX ccube cE cGam cGam' γ β aw rM γr CinvU θU CI δI Sb hRW2 hRXW γb
    (uaKQ hD) (uaKQs hD) (gwsW hD 2 two_le_two_nat) (gwsK hme heM hD G hG 2 two_le_two_nat) (uaωPd hD RW hRW2)
    (uaKPd hG hD hme heM RW hRW2) (uaωW hD RW hRW2) (uaKW hG hD hme heM RW hRW2) (lwTRW hD RW hRW2)
    (lwTRK hG hme heM hD RW hRW2) (walkZ hD RW) (uaKD hD) (vwTLW hD RW hRW2) (vwTLK hG hme heM hD RW hRW2)
    (supWalkRev hD RW) (uaW3 hD hme heM) (pwPW (supWalk hD RW) (sbiWT hD RW hRW2)) (uaKPP hG hD hme heM RW hRW2)
    (dwTW hD RW hRW2) (dwTK hme heM hD G hG RW hRW2) (walkZ hD RW) (walkZ hD RW)

/-- **The input families of `lem:unit-second-entry` at the families of the lemmata of the proof** (the inputs of
`USEAt`). -/
def useAtIn {S : SeqDom} {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw hmw hC).mM) (RW RX : ℕ) (hRW2 : 2 ≤ RW)
    (hRXW : RX ≤ RW) (γb : ℝ) : USEIn (N := N) mw hmw hC hD RW RX :=
  ⟨hRW2, hRXW, γb, uaKQ hD, uaKQs hD, _, gwsW hD 2 two_le_two_nat, gwsK hme heM hD G hG 2 two_le_two_nat, _, uaωPd hD RW hRW2,
    uaKPd hG hD hme heM RW hRW2, _, uaωW hD RW hRW2, uaKW hG hD hme heM RW hRW2, _, lwTRW hD RW hRW2,
    lwTRK hG hme heM hD RW hRW2, _, walkZ hD RW, uaKD hD, _, vwTLW hD RW hRW2, vwTLK hG hme heM hD RW hRW2, _,
    supWalkRev hD RW, uaW3 hD hme heM, _, pwPW (supWalk hD RW) (sbiWT hD RW hRW2), uaKPP hG hD hme heM RW hRW2, _,
    dwTW hD RW hRW2, dwTK hme heM hD G hG RW hRW2, walkZ hD RW, walkZ hD RW⟩

open Classical in
/-- **The families of `lem:unit-second-entry`(i), (ii) at the families of the lemmata of the proof** (`useFams` at the
inputs of `USEAt`). -/
def useAtFams {S : SeqDom} {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw hmw hC).mM) (RW RX : ℕ) (hRW2 : 2 ≤ RW)
    (hRXW : RX ≤ RW) (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (γb : ℝ) : USEFams (N := N) mw hmw hC hD RW :=
  useFams mw hmw hC hG Sb (useAtIn mw hmw hC hG hD hme heM RW RX hRW2 hRXW γb)

open Classical in
/-- **`lem:unit-second-entry`** (core l. 10780), on a wide Dirichlet domain `Ω_D`, with the constants of `lem:unit-inverse-walks`(iv) before
the thresholds (see the module documentation). -/
def UnitSecondEntryStatementT' (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 →
  ∀ (CinvU θU γr : ℝ), 0 ≤ CinvU → 0 < θU → 0 < γr →
  ∃ (m₀ e₀ mw : ℕ) (Mst cc₀ cE₀ cG₀ aw₀ δD γb : ℝ), 0 < cc₀ ∧ 0 < cE₀ ∧ 0 < cG₀ ∧ 0 < aw₀ ∧ 0 < δD ∧
  let RX := 50 * R₀.L
  let RW := 200 * R₀.L
  ∀ (ccube cE cGam cGam' aw : ℝ), 0 < ccube → ccube ≤ cc₀ → 0 < cE → cE ≤ cE₀ → 0 < cGam → cGam ≤ cG₀ →
    0 < cGam' → cGam' ≤ cGam → 0 < aw → aw ≤ aw₀ →
  let δI := min δD θU / 2 ^ 24
  ∀ mM : ℕ, ∃ (CI γU : ℝ), 0 ≤ CI ∧ 0 < γU ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γU →
  ∀ {rM : ℝ} (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 27 ≤ S.R →
  ∀ (mw' : ℕ) (hmw : mw' ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw'),
  (walkSeq S n mw' hmw hC).mM = mM →
  ∀ (hM : 12 ≤ (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM)
    (hR : 12 * (walkSeq S n mw' hmw hC).L ≤ (walkSeq S n mw' hmw hC).R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw' hmw hC).mM),
    WalkSetting R₀ m₀ e₀ mw Mst (walkSeq S n mw' hmw hC) e m' →
    27 * ((20 + 2 * RW) * (walkSeq S n mw' hmw hC).L) ≤ (walkSeq S n mw' hmw hC).R →
  ∀ {ΩD : Set (Tor (ellT (walkSeq S n mw' hmw hC).L (walkSeq S n mw' hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw' hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
  ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
  USEAt mw' hmw hC hG hD hme heM RW RX (two_le_200L R₀) (by show 50 * R₀.L ≤ 200 * R₀.L; omega)
    ccube cE cGam cGam' γ β aw rM γr CinvU θU CI δI Sb γb

end WalkFamilies
end CoreLean

end
