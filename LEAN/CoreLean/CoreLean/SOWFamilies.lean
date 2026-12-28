module

public import CoreLean.WalkSer
public import CoreLean.LW2a
public import CoreLean.LB1
public import CoreLean.MW2a
public import CoreLean.MW2f1
public import CoreLean.MW4c2a

@[expose] public section

/-!
# The families of walk terms of `lem:second-operator-walks` on a wide Dirichlet domain `Ω_D`, as explicit objects

The families which enter `cor:landau-block-inverse`, `lem:minimiser-walks` and `lem:second-operator-walks` on one
sequence of the torus, as functions of the setting (the sequence, the Dirichlet data `hD` with `Ω_D = 𝕋`, the radii
`2 ≤ R_W`, `R_X ≤ R_W`, the scales `m' + 1 ≤ e ≤ m_M - 1`, the mass `γ_b`):

* the factors `Qh²` and `Q^*h̄²` of `lem:local-units`(ii) on the walks `(□, 0)` (`tKQ`, `tKQs`);
* `G` of `thm:walk-structure` with the radii at most `2`, lifted to the radius `R_W`, at the reset quadruples (`tωG`,
  `tKG`);
* `G_π`, `G_π - G` and `𝔰 ↦ G_π f_𝔰` of `lem:landau-walks` (`tωP`, `tKP`, `tωPd`, `tKPd`, `tωW`, `tKW`);
* `Y = Qh²·G·Q^*h̄²` and `(Y + 𝒵)^{-1}` of `lem:block-inverse-walks`(iii) (`tωYB`, `tωY`, `tKY`);
* `(QG_πQ^* + 𝒵)^{-1}` and `𝒯` of `lem:minimiser-walks`(iii) (`tωM`, `tKM`, `tωTm`, `tKTm`), and the family of
  `Δ^{(2)}` of (iv) on the doubled walks (`tωΔ`, `tKΔ`). -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing SFBounds

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The terms `Qh²_□` of `lem:local-units`(ii). -/
abbrev tKQ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] :
    DCube hD → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (LBond S → Mat) :=
  fun q Φ => LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ
    HL (fun x => hWDir S hM hR hD q.1 x ^ 2))

/-- The terms `Q^*h̄²_□` of `lem:local-units`(ii). -/
abbrev tKQs {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] :
    DCube hD → Quad S N → (LBond S → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  fun q Φ => LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ
    ConcretePairing.mulW (fun c : LBond S =>
      (((hWDir S hM hR hD q.1 (BlockFormDirichlet.LayerBump.initialFine S c)) ^ 2 : ℝ) : ℂ)))

/-- The walks of `G` (`thm:walk-structure` at the radius `2`) lifted to the radius `R_W`. -/
abbrev tωG {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ} (hRW : 2 ≤ RW) :
    gwsIdx hD 2 two_le_two_nat → RWalk hD RW :=
  fun ι => (gwsW hD 2 two_le_two_nat ι).lift hRW

/-- The terms of `G` at the reset quadruples. -/
abbrev tKG {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput) :
    gwsIdx hD 2 two_le_two_nat → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  fun ι Φ => gwsK hme heM hD G hG 2 two_le_two_nat ι Φ.reset

/-- The walks of `G_π` (`lem:landau-walks`(ii)). -/
abbrev tωP {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW) :=
  Sum.elim (gwsW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW))

/-- The terms of `G_π`. -/
abbrev tKP {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    (RW : ℕ) (hRW : 2 ≤ RW) :=
  lwKU (ωW' := dwTW hD RW hRW) (ωV := vwTIIW hD RW hRW) (ωF := gwsW hD RW hRW) (dwTK hme heM hD G hG RW hRW)
    (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)

/-- The walks of `G_π - G`. -/
abbrev tωPd {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW) :=
  lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (gwsW hD RW hRW)

/-- The terms of `G_π - G`. -/
abbrev tKPd {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    (RW : ℕ) (hRW : 2 ≤ RW) :=
  lwKP (ωW' := dwTW hD RW hRW) (ωV := vwTIIW hD RW hRW) (ωF := gwsW hD RW hRW) (dwTK hme heM hD G hG RW hRW)
    (vwTIIK hG hme heM hD RW hRW) (gwsK hme heM hD G hG RW hRW)

/-- The walks of `𝔰 ↦ G_π f_𝔰`. -/
abbrev tωW {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW) :=
  Sum.elim (dwTW hD RW hRW) (lwJPW (dwTW hD RW hRW) (vwTIIW hD RW hRW) (dwTW hD RW hRW))

/-- The terms of `𝔰 ↦ G_π f_𝔰`. -/
abbrev tKW {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    (RW : ℕ) (hRW : 2 ≤ RW) :=
  lwKU (ωW' := dwTW hD RW hRW) (ωV := vwTIIW hD RW hRW) (ωF := dwTW hD RW hRW) (dwTK hme heM hD G hG RW hRW)
    (vwTIIK hG hme heM hD RW hRW) (dwTK hme heM hD G hG RW hRW)

/-- The walks of `Y = Qh²·G·Q^*h̄²`. -/
abbrev tωYB {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ} (hRW : 2 ≤ RW) :=
  tripleWalk (walkZ hD RW) (tωG hD hRW) (walkZ hD RW)

/-- The terms of `Y`. -/
abbrev tKYB {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    {RW : ℕ} (hRW : 2 ≤ RW) :
    TripleIdx (walkZ hD RW) (tωG hD hRW) (walkZ hD RW) → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat) :=
  fun t Φ => (tKQ hD t.1.1 Φ).comp ((tKG hme heM hD G hG t.1.2.1 Φ).comp (tKQs hD t.1.2.2 Φ))

/-- The walks of `(Y + 𝒵)^{-1}` (`lem:block-inverse-walks`(iii)). -/
abbrev tωY {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRW : 2 ≤ RW)
    (hRXW : RX ≤ RW) :=
  biPW hD hRXW (tωYB hD hRW)

/-- The terms of `(Y + 𝒵)^{-1}`. -/
abbrev tKY {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ) :=
  biPK hG hD hRXW γb (tKYB hme heM hD G hG hRW) (tωYB hD hRW)

/-- The walks of `(QG_πQ^* + 𝒵)^{-1}` (`cor:landau-block-inverse`(ii)). -/
abbrev tωM {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRW : 2 ≤ RW)
    (hRXW : RX ≤ RW) :=
  Sum.elim (tωY hD hRW hRXW) (pbJPW (tωY hD hRW hRXW) (trip3W (walkZ hD RW) (tωPd hD RW hRW) (walkZ hD RW)))

/-- The terms of `(QG_πQ^* + 𝒵)^{-1}`. -/
abbrev tKM {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ) :=
  pbK (ωY := tωY hD hRW hRXW) (ωZ := trip3W (walkZ hD RW) (tωPd hD RW hRW) (walkZ hD RW))
    (tKY hme heM hD G hG hRW hRXW γb)
    (lbKZ (ωQ := walkZ hD RW) (ωP := tωPd hD RW hRW) (ωQs := walkZ hD RW) (tKQ hD)
      (tKPd hme heM hD G hG RW hRW) (tKQs hD))

/-- The walks of `𝒯` (`lem:minimiser-walks`(iii)). -/
abbrev tωTm {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRW : 2 ≤ RW)
    (hRXW : RX ≤ RW) :=
  trip3W (tωM hD hRW hRXW) (walkZ hD RW) (tωW hD RW hRW)

/-- The terms of `𝒯`. -/
abbrev tKTm {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ) :=
  fun (t : Trip3 (tωM hD hRW hRXW) (walkZ hD RW) (tωW hD RW hRW)) (Φ : Quad S N) =>
    (tKM hme heM hD G hG hRW hRXW γb t.1.1 Φ).comp ((tKQ hD t.1.2.1 Φ).comp (tKW hme heM hD G hG RW hRW t.1.2.2 Φ))

/-- The walks of `Δ^{(2)}` (`lem:minimiser-walks`(iv)): the doubled walks of `𝒯`. -/
abbrev tωΔ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRW : 2 ≤ RW)
    (hRXW : RX ≤ RW) :=
  fun t => (tωTm hD hRW hRXW t).double

/-- The terms of `Δ^{(2)}`. -/
abbrev tKΔ {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ) :=
  fun t Φ => deltaTerm (tωTm hD hRW hRXW t) (tKTm hme heM hD G hG hRW hRXW γb t) Φ

/-! ### `lem:minimiser-walks`(i), (ii) -/

/-- The terms of `H = G_πQ^*h̄²(QG_πQ^* + 𝒵)^{-1}` (`lem:minimiser-walks`(i)), on the walks
`trip3W (tωP hD RW hRW) (walkZ hD RW) (tωM hD hRW hRXW)`. -/
abbrev tKH {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ) :
    Trip3 (tωP hD RW hRW) (walkZ hD RW) (tωM hD hRW hRXW) → Quad S N →
      (LBond S → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  fun t Φ => (tKP hme heM hD G hG RW hRW t.1.1 Φ).comp ((tKQs hD t.1.2.1 Φ).comp
    (tKM hme heM hD G hG hRW hRXW γb t.1.2.2 Φ))

/-- The terms of `H₀ = GQ^*h̄²Y^{-1}` (`lem:minimiser-walks`(ii)), on the walks
`trip3W (tωG hD hRW) (walkZ hD RW) (tωY hD hRW hRXW)`. -/
abbrev tKH0 {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ) :
    Trip3 (tωG hD hRW) (walkZ hD RW) (tωY hD hRW hRXW) → Quad S N →
      (LBond S → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  fun t Φ => (tKG hme heM hD G hG t.1.1 Φ).comp ((tKQs hD t.1.2.1 Φ).comp
    (tKY hme heM hD G hG hRW hRXW γb t.1.2.2 Φ))

/-! ### `lem:second-operator-walks` -/

/-- The walks of the chains of `GΔ^{(2)}`. -/
abbrev tωC {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRW : 2 ≤ RW)
    (hRXW : RX ≤ RW) :=
  serW (prodW (tωG hD hRW) (tωΔ hD hRW hRXW))

/-- The terms of the chains of `GΔ^{(2)}`. -/
abbrev tKC {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ) :=
  serK (ω := prodW (tωG hD hRW) (tωΔ hD hRW hRXW))
    (prodK (ω := tωG hD hRW) (ω' := tωΔ hD hRW hRXW) (tKG hme heM hD G hG) (tKΔ hme heM hD G hG hRW hRXW γb))

/-- The walks of `G_c - G = ∑(GΔ^{(2)})^n·G` (`lem:second-operator-walks`(i)). -/
abbrev tωA {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRW : 2 ≤ RW)
    (hRXW : RX ≤ RW) :=
  prodW (tωC hD hRW hRXW) (tωG hD hRW)

/-- The terms of `G_c - G`. -/
abbrev tKA {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ) :=
  prodK (ω := tωC hD hRW hRXW) (ω' := tωG hD hRW) (tKC hme heM hD G hG hRW hRXW γb) (tKG hme heM hD G hG)

/-- The walks of `G_c`. -/
abbrev tωB {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRW : 2 ≤ RW)
    (hRXW : RX ≤ RW) :=
  Sum.elim (tωG hD hRW) (tωA hD hRW hRXW)

/-- The terms of `G_c`. -/
abbrev tKB {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ) :=
  Sum.elim (tKG hme heM hD G hG) (tKA hme heM hD G hG hRW hRXW γb)

/-- The walks of `(G_c - G)f` (`lem:second-operator-walks`(iv)). -/
abbrev tωD {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRW : 2 ≤ RW)
    (hRXW : RX ≤ RW) :=
  prodW (tωC hD hRW hRXW) (dwTW hD RW hRW)

/-- The terms of `(G_c - G)f`. -/
abbrev tKD {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ) :=
  prodK (ω := tωC hD hRW hRXW) (ω' := dwTW hD RW hRW) (tKC hme heM hD G hG hRW hRXW γb)
    (dwTK hme heM hD G hG RW hRW)

/-- The walks of `G_c f`. -/
abbrev tωE {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRW : 2 ≤ RW)
    (hRXW : RX ≤ RW) :=
  Sum.elim (dwTW hD RW hRW) (tωD hD hRW hRXW)

/-- The terms of `G_c f`. -/
abbrev tKE {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ) :=
  Sum.elim (dwTK hme heM hD G hG RW hRW) (tKD hme heM hD G hG hRW hRXW γb)

/-- The walks of `𝒵_c = Q(G_c - G)Q^*` (`lem:second-operator-walks`(ii)). -/
abbrev tωZ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRW : 2 ≤ RW)
    (hRXW : RX ≤ RW) :=
  trip3W (walkZ hD RW) (tωA hD hRW hRXW) (walkZ hD RW)

/-- The terms of `𝒵_c`. -/
abbrev tKZ {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ) :=
  lbKZ (ωQ := walkZ hD RW) (ωP := tωA hD hRW hRXW) (ωQs := walkZ hD RW) (tKQ hD)
    (tKA hme heM hD G hG hRW hRXW γb) (tKQs hD)

/-- The walks of `(Y + 𝒵 + 𝒵_c)^{-1}`. -/
abbrev tωI {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRW : 2 ≤ RW)
    (hRXW : RX ≤ RW) :=
  Sum.elim (tωY hD hRW hRXW) (pbJPW (tωY hD hRW hRXW) (tωZ hD hRW hRXW))

/-- The terms of `(Y + 𝒵 + 𝒵_c)^{-1}`. -/
abbrev tKI {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ) :=
  pbK (ωY := tωY hD hRW hRXW) (ωZ := tωZ hD hRW hRXW) (tKY hme heM hD G hG hRW hRXW γb)
    (tKZ hme heM hD G hG hRW hRXW γb)

/-- The walks of `Q^*h̄²(Y + 𝒵 + 𝒵_c)^{-1}Qh²·G_c f`. -/
abbrev tωT3 {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRW : 2 ≤ RW)
    (hRXW : RX ≤ RW) :=
  prodW (walkZ hD RW) (prodW (tωI hD hRW hRXW) (prodW (walkZ hD RW) (tωE hD hRW hRXW)))

/-- The terms of `Q^*h̄²(Y + 𝒵 + 𝒵_c)^{-1}Qh²·G_c f`. -/
abbrev tKT3 {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ) :=
  prodK (ω := walkZ hD RW) (ω' := prodW (tωI hD hRW hRXW) (prodW (walkZ hD RW) (tωE hD hRW hRXW))) (tKQs hD)
    (prodK (ω := tωI hD hRW hRXW) (ω' := prodW (walkZ hD RW) (tωE hD hRW hRXW)) (tKI hme heM hD G hG hRW hRXW γb)
      (prodK (ω := walkZ hD RW) (ω' := tωE hD hRW hRXW) (tKQ hD) (tKE hme heM hD G hG hRW hRXW γb)))

/-- The walks of `G̃f` (`lem:second-operator-walks`(iv), the last family). -/
abbrev tωGt {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRW : 2 ≤ RW)
    (hRXW : RX ≤ RW) :=
  Sum.elim (tωE hD hRW hRXW) (prodW (tωB hD hRW hRXW) (tωT3 hD hRW hRXW))

/-- The terms of `G̃f`: `G_c f - G_c·Q^*h̄²(Y + 𝒵 + 𝒵_c)^{-1}Qh²·G_c f`. -/
abbrev tKGt {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (hG : G.LieInput)
    {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ) :=
  Sum.elim (tKE hme heM hD G hG hRW hRXW γb)
    (fun (q : ProdIdx (tωB hD hRW hRXW) (tωT3 hD hRW hRXW)) (Φ : Quad S N) =>
      -(prodK (ω := tωB hD hRW hRXW) (ω' := tωT3 hD hRW hRXW) (tKB hme heM hD G hG hRW hRXW γb)
        (tKT3 hme heM hD G hG hRW hRXW γb) q Φ))

end WalkFamilies
end CoreLean

end
