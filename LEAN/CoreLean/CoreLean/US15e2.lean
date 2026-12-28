module

public import CoreLean.US15e4

@[expose] public section

/-! # `lem:unit-second-entry`, US15e2: the statement on one walk sequence

BALABAN_CORE.tex, `lem:unit-second-entry`, on one walk sequence `T` of the torus: with the outputs of `use_mw_X` (the
family of `Δ^{(2)}` on sources, `G₁` of the Dirichlet problem, the families of `Q`, `Q^*`, `G` and of
`(Y + Σ𝒵)^{-1}`), the families of `GΔ'_π`, `D_𝐔h²_□`, `λ`, the scalar walks (ii), `P`, `𝒞_□`, `𝔰 ↦ Gf_𝔰` on `𝔔_X`, the
unit-map inputs and the one-cube families of `𝒞^T_□`, `𝒞^U_□` on `𝔔_{ΓX}`, and the family of `(x + Γ_S(𝐔, 0))^{-1}`,
the body of `UnitSecondEntryStatementT` (`USEBody`) holds on the sequence under the numerical conditions `USENum`
(`use_i_X`, `use_ii_X`).
* `useBD2_nonneg`, `useBO_nonneg`, `USEBody`, `USENum`, `use_perS_T`. -/

open scoped Matrix.Norms.L2Operator


noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge SmallFieldBlocks

open scoped Classical
open PairConcrete

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {n : ℕ}

local notation "Fm" => Form1 N (nn (hS S) S.mT S.k n)
local notation "Dat" => (LBond (oldSeq S n) → Mat)
local notation "Cc" => {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n}

variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC
local notation "E3" => (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
  Form1 N (SequenceAverages.N0 T))

open SmallFieldDecay

omit [NeZero N] in
/-- The constant of the family of `Δ^{(2)}` on sources is nonnegative. -/
lemma useBD2_nonneg (W : SeqDom) (N RW : ℕ) {δ₀ θΓ Cinv Clf Cπ KC2 γ : ℝ} (hCinv : 0 ≤ Cinv) (hClf : 0 ≤ Clf)
    (hCπ : 0 ≤ Cπ) (hKC2 : 0 ≤ KC2) (hγ : 0 ≤ γ) :
    let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
    let N2 := countN2 W.L RW
    let CXinv₀ := Cinv * (1 + (W.toContSeq).c1 (1 / 4) (δD / 4))
    let CT₀ := (W.toContSeq).c1 (1 / 4) (δD / 2 ^ 3) * (W.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * (W.L : ℝ) ^ 3 *
      N2 ^ 2 * CXinv₀ * Clf * Cπ
    let CΔs := 48 * N * KC2 * cse W * (W.L : ℝ) ^ 6 * (W.toContSeq).c1 (1 / 4) (δD / 2 ^ 4) *
      Real.exp ((2 * (2 + 16 * (W.L : ℝ)) + (4 + 16 * (W.L : ℝ))) / 4)
    0 ≤ CΔs * CT₀ * γ := by
  intro δD N2 CXinv₀ CT₀ CΔs
  have := c1_nonneg (S := W) (1 / 4) (δD / 2 ^ 4)
  have := c1_nonneg (S := W) (1 / 4) (δD / 2 ^ 3)
  have := c1_nonneg (S := W) (1 / 4) (δ₀ / 2 ^ 18)
  have := c1_nonneg (S := W) (1 / 4) (δD / 4)
  have := cse_nonneg W
  have hN2 : 0 ≤ N2 := by unfold N2 countN2; positivity
  have h1 : 0 ≤ CXinv₀ := mul_nonneg hCinv (by linarith)
  have h2 : 0 ≤ CT₀ := by unfold CT₀; positivity
  have h3 : 0 ≤ CΔs := by unfold CΔs; positivity
  positivity

omit [NeZero N] in
/-- The constants of (i) are nonnegative. -/
lemma useBO_nonneg (W : SeqDom) (N RW : ℕ) {δu θR BD2 BD BL Bt BPP BC BG BF : ℝ} (hθR : 0 ≤ θR) (hBD2 : 0 ≤ BD2)
    (hBD : 0 ≤ BD) (hBL : 0 ≤ BL) (hBt : 0 ≤ Bt) (hBPP : 0 ≤ BPP) (hBC : 0 ≤ BC) (hBG : 0 ≤ BG) (hBF : 0 ≤ BF) :
    let N2 := countN2 W.L RW
    let BGP := gptB W N RW (32 * δu) Bt BPP BC BG BF
    let BPc := 1 + (W.toContSeq).c1 (1 / 4) (2 * δu) * (W.L : ℝ) * N2 * BD * BL
    let θ₁ := useTheta W RW δu θR BGP BD2 BPc
    0 ≤ (W.toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * W.L * N2 * (2 * θ₁) * BG ∧
      0 ≤ (W.toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * W.L * N2 * (2 * θ₁) * BF := by
  intro N2 BGP BPc θ₁
  have := c1_nonneg (S := W) (1 / 4) (2 * δu)
  have := c1_nonneg (S := W) (1 / 4) (δu / 2 ^ 3)
  have hN2 : 0 ≤ N2 := by unfold N2 countN2; positivity
  have hP : 0 ≤ BPc := by unfold BPc; positivity
  have hθ : 0 ≤ θ₁ := useTheta_nonneg W RW hθR (gptB_nonneg W N RW hBt hBPP hBC hBG hBF) hBD2 hP
  exact ⟨by positivity, by positivity⟩

/-- The index types, walks and terms of the families of `lem:unit-second-entry`(i) (the products of the chains of
`ℛ^{(1)}` with `G` and with `𝔰 ↦ Gf_𝔰`) and (ii) (the products along the linked triples) on a walk sequence. -/
structure USEFams {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) : Type 1 where
  IO : Type
  ωO : IO → RWalk hD RW
  KO : IO → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T)
  IO' : Type
  ωO' : IO' → RWalk hD RW
  KO' : IO' → Quad T N → (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)) →L[ℂ] Form1 N (SequenceAverages.N0 T)
  I : Type
  ω : I → RWalk hD RW
  K : I → Quad T N → (LBond T → Mat) →L[ℂ] (LBond T → Mat)

/-- **The input families of `lem:unit-second-entry`** on a walk sequence: the factors `Qh²_□`, `Q^*h̄²_□`, `G`
(radii at most `2`), the families of `𝒫 − G` and `𝔰 ↦ G_πf_𝔰` of `lem:landau-walks`, `ℛ`, `Dh²_□`, `Λ`, the transposed
walks of `lem:scalar-walk-expansion` with their terms `W^T`, `P`, `𝔰 ↦ Gf_𝔰`, and the one-cube walks of `𝒞^T_□`, `𝒞^U_□`. -/
structure USEIn {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (S.IsWide ΩD)] (RW RX : ℕ) : Type 1 where
  hRW2 : 2 ≤ RW
  hRXW : RX ≤ RW
  γb : ℝ
  KQ : DCube hD → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] (LBond T → Mat)
  KQs : DCube hD → Quad T N → (LBond T → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 T)
  IG : Type
  ωG : IG → RWalk hD 2
  KG : IG → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T)
  IPd : Type
  ωPd : IPd → RWalk hD RW
  KPd : IPd → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T)
  IW : Type
  ωW : IW → RWalk hD RW
  KW : IW → Quad T N → (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)) →L[ℂ] Form1 N (SequenceAverages.N0 T)
  IR : Type
  ωR : IR → RWalk hD RW
  KR : IR → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T)
  ID : Type
  ωDf : ID → RWalk hD RW
  KDf : ID → Quad T N → (Site (SequenceAverages.N0 T) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 T)
  IL : Type
  ωL : IL → RWalk hD RW
  KL : IL → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] (Site (SequenceAverages.N0 T) → Mat)
  IT : Type
  ωT3 : IT → RWalk hD RW
  W3 : IT → Config N (SequenceAverages.N0 T) → Module.End ℂ (Site (SequenceAverages.N0 T) → Mat)
  IPP : Type
  ωPP : IPP → RWalk hD RW
  KPP : IPP → Quad T N → (Site (SequenceAverages.N0 T) → Mat) →L[ℂ] (Site (SequenceAverages.N0 T) → Mat)
  IGW : Type
  ωGW : IGW → RWalk hD RW
  KGW : IGW → Quad T N → (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)) →L[ℂ] Form1 N (SequenceAverages.N0 T)
  ωTc : DCube hD → RWalk hD RW
  ωUc : DCube hD → RWalk hD RW

/-- The walks of `G` lifted to `R_W`. -/
def uωGr {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) : P.IG → RWalk hD RW :=
  fun ι => (P.ωG ι).lift P.hRW2

/-- The terms of `G` at the reset quadruples. -/
def uKGr {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) : P.IG → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T) :=
  fun ι Φ => P.KG ι Φ.reset

/-- The walks of `Y = QG_πQ^*`. -/
def uωYB {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  tripleWalk (walkZ hD RW) (uωGr mw hmw hC P) (walkZ hD RW)

/-- The walks of `(Y + 𝒵)^{-1}`. -/
def uωY {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  biPW hD P.hRXW (uωYB mw hmw hC P)

/-- The terms of `(Y + 𝒵)^{-1}`. -/
def uKY {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  biPK hG hD P.hRXW P.γb (fun (t : TripleIdx (walkZ hD RW) (uωGr mw hmw hC P) (walkZ hD RW)) (Φ : Quad T N) =>
    (P.KQ t.1.1 Φ).comp (((uKGr mw hmw hC P) t.1.2.1 Φ).comp (P.KQs t.1.2.2 Φ))) (uωYB mw hmw hC P)

/-- The walks of `(QG_πQ^* + 𝒵)^{-1}`. -/
def uωM {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  Sum.elim (uωY mw hmw hC P) (pbJPW (uωY mw hmw hC P) (trip3W (walkZ hD RW) P.ωPd (walkZ hD RW)))

/-- The terms of `(QG_πQ^* + 𝒵)^{-1}`. -/
def uKM {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  pbK (ωY := (uωY mw hmw hC P)) (ωZ := trip3W (walkZ hD RW) P.ωPd (walkZ hD RW)) (uKY mw hmw hC hG P)
    (lbKZ (ωQ := (walkZ hD RW)) (ωP := P.ωPd) (ωQs := (walkZ hD RW)) P.KQ P.KPd P.KQs)

/-- The walks of `𝒯`. -/
def uωTm {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  trip3W (uωM mw hmw hC P) (walkZ hD RW) P.ωW

/-- The terms of `𝒯`. -/
def uKTm {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  fun (t : Trip3 (uωM mw hmw hC P) (walkZ hD RW) P.ωW) (Φ : Quad T N) =>
    ((uKM mw hmw hC hG P) t.1.1 Φ).comp ((P.KQ t.1.2.1 Φ).comp (P.KW t.1.2.2 Φ))

/-- The walks of `Δ^{(2)}`: the doubled walks of `𝒯`. -/
def uωD2 {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  fun t => ((uωTm mw hmw hC P) t).double

/-- The terms of `Δ^{(2)}`. -/
def uKD2 {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  fun t (Φ : Quad T N) => deltaTerm ((uωTm mw hmw hC P) t) ((uKTm mw hmw hC hG P) t) Φ

/-- The walks of `G𝒫^T`. -/
def uωGP {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  gptW hD P.ωT3 P.ωPP (uωGr mw hmw hC P) P.ωGW

/-- The terms of `G𝒫^T`. -/
def uKGP {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  gptK hG hD (ωT := P.ωT3) (ωP := P.ωPP) (ωF := P.ωGW) P.W3 P.KPP (uKGr mw hmw hC P) P.KGW

/-- The walks of `𝒫 = h² − Dh²Λ`. -/
def uωPc {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  Sum.elim (walkZ hD RW) (prodW P.ωDf P.ωL)

/-- The terms of `𝒫`. -/
def uKPc {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  Sum.elim (fun (q : DCube hD) (_ : Quad T N) => hmul1L (h2D hD q.1))
    (fun (x : ProdIdx P.ωDf P.ωL) (Φ : Quad T N) => -((P.KDf x.1.1 Φ).comp (P.KL x.1.2 Φ)))

/-- The walks of `ℛ^{(1)} = ℛ ∪ G𝒫^TΔ^{(2)}𝒫`. -/
def uωR1 {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  Sum.elim P.ωR (prodW (prodW (uωGP mw hmw hC P) (uωD2 mw hmw hC P)) (uωPc mw hmw hC P))

/-- The terms of `ℛ^{(1)}`. -/
def uKR1 {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  Sum.elim P.KR (prodK (ω := prodW (uωGP mw hmw hC P) (uωD2 mw hmw hC P)) (ω' := (uωPc mw hmw hC P))
    (prodK (ω := (uωGP mw hmw hC P)) (ω' := (uωD2 mw hmw hC P)) (uKGP mw hmw hC hG P) (uKD2 mw hmw hC hG P)) (uKPc mw hmw hC P))

/-- The walks of the products of the chains of `ℛ^{(1)}` with `G`. -/
def uωO {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  prodW (serW (uωR1 mw hmw hC P)) (uωGr mw hmw hC P)

/-- The terms of the products of the chains of `ℛ^{(1)}` with `G`. -/
def uKO {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  prodK (ω := serW (uωR1 mw hmw hC P)) (ω' := (uωGr mw hmw hC P)) (serK (ω := (uωR1 mw hmw hC P)) (uKR1 mw hmw hC hG P)) (uKGr mw hmw hC P)

/-- The walks of the products of the chains of `ℛ^{(1)}` with `𝔰 ↦ Gf_𝔰`. -/
def uωO' {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  prodW (serW (uωR1 mw hmw hC P)) P.ωGW

/-- The terms of the products of the chains of `ℛ^{(1)}` with `𝔰 ↦ Gf_𝔰`. -/
def uKO' {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  prodK (ω := serW (uωR1 mw hmw hC P)) (ω' := P.ωGW) (serK (ω := (uωR1 mw hmw hC P)) (uKR1 mw hmw hC hG P)) P.KGW

/-- The walks of `𝒵 = Qh²(∑ℛ^{(1)n})GQ^*h̄²`. -/
def uωZ {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  prodW (walkZ hD RW) (prodW (uωO mw hmw hC P) (walkZ hD RW))

/-- The terms of `𝒵`. -/
def uKZ {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  prodK (ω := (walkZ hD RW)) (ω' := prodW (uωO mw hmw hC P) (walkZ hD RW)) P.KQ (prodK (ω := (uωO mw hmw hC P)) (ω' := (walkZ hD RW)) (uKO mw hmw hC hG P) P.KQs)

/-- The walks of `(Y + 𝒵)^{-1}` with the second `𝒵`. -/
def uω₁ {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  Sum.elim (uωY mw hmw hC P) (pbJPW (uωY mw hmw hC P) (uωZ mw hmw hC P))

/-- The terms of `(Y + 𝒵)^{-1}` with the second `𝒵`. -/
def uK₁ {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  pbK (ωY := (uωY mw hmw hC P)) (ωZ := (uωZ mw hmw hC P)) (uKY mw hmw hC hG P) (uKZ mw hmw hC hG P)

/-- The walks of `𝒯^{(1)}`. -/
def uωTT {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  trip3W (uω₁ mw hmw hC P) (walkZ hD RW) (Sum.elim P.ωGW (uωO' mw hmw hC P))

/-- The terms of `𝒯^{(1)}`. -/
def uKTT {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (P : USEIn (N := N) mw hmw hC hD RW RX) :=
  fun (t : Trip3 (uω₁ mw hmw hC P) (walkZ hD RW) (Sum.elim P.ωGW (uωO' mw hmw hC P))) (Φ : Quad T N) =>
    ((uK₁ mw hmw hC hG P) t.1.1 Φ).comp ((P.KQ t.1.2.1 Φ).comp (Sum.elim P.KGW (uKO' mw hmw hC hG P) t.1.2.2 Φ))

open Classical in
/-- **The families of `lem:unit-second-entry`(i), (ii)** from the input families: the products of the chains of
`ℛ^{(1)}` with `G` and with `𝔰 ↦ Gf_𝔰`, and the products along the linked triples of (ii). -/
def useFams {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R} {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (P : USEIn (N := N) mw hmw hC hD RW RX) :
    USEFams (N := N) mw hmw hC hD RW :=
  let I := ProdIdx P.ωTc (prodW (Sum.elim (pbJPW (uωY mw hmw hC P) (uωZ mw hmw hC P)) (fun t => ((uωTT mw hmw hC P) t).double)) P.ωUc)
  let ω := prodW P.ωTc (prodW (Sum.elim (pbJPW (uωY mw hmw hC P) (uωZ mw hmw hC P)) (fun t => ((uωTT mw hmw hC P) t).double)) P.ωUc)
  let fT := fun ι : I => ι.1.1
  let fM := fun ι : I => ι.1.2.1.1
  let fU := fun ι : I => ι.1.2.1.2
  let Kf : I → Quad T N → (LBond T → Mat) →L[ℂ] (LBond T → Mat) := (fun (ι : I) (Φ' : Quad (walkSeq S n mw hmw hC) N) => ((restrS S n Sb).comp (projD hG (walkSeq S n mw hmw hC))).comp
        ((((hMul (hsq hD (fT ι).1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))).comp
          ((Sum.elim (fun (j : _) (Φ'' : Quad (walkSeq S n mw hmw hC) N) =>
              ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
                (((uK₁ mw hmw hC hG P) (Sum.inr j) Φ'').comp ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n))))) (fun t Φ => jTerm mw hmw hC ((uωTT mw hmw hC P) t) ((uKTT mw hmw hC hG P) t) Φ) (fM ι) Φ').comp
            ((hMul (hsq hD (fU ι).1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n))))).comp
          (restrS S n Sb)))
  ⟨ProdIdx (serW (uωR1 mw hmw hC P)) (uωGr mw hmw hC P), (uωO mw hmw hC P), (uKO mw hmw hC hG P), ProdIdx (serW (uωR1 mw hmw hC P)) P.ωGW, (uωO' mw hmw hC P),
    (uKO' mw hmw hC hG P), I, ω, Kf⟩

open Classical in
/-- **The body of `UnitSecondEntryStatementT`** on one walk sequence. -/
def USEBody {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (S.IsWide ΩD)] (RW RX : ℕ)
    (ccube cE cGam cGam' γ β aw rM γr CinvU θU CI δI : ℝ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (hRW2 : 2 ≤ RW) (hRXW : RX ≤ RW) (γb : ℝ)
    (KQ : DCube hD → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] (LBond T → Mat))
    (KQs : DCube hD → Quad T N → (LBond T → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 T))
    {IG IPd IW : Type} (ωG : IG → RWalk hD 2) (KG : IG → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T))
    (ωPd : IPd → RWalk hD RW) (KPd : IPd → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T))
    (ωW : IW → RWalk hD RW) (KW : IW → Quad T N → (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)) →L[ℂ] Form1 N (SequenceAverages.N0 T))
    {IR ID IL IT IPP IGW : Type} (ωR : IR → RWalk hD RW) (KR : IR → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T))
    (ωDf : ID → RWalk hD RW) (KDf : ID → Quad T N → (Site (SequenceAverages.N0 T) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 T))
    (ωL : IL → RWalk hD RW) (KL : IL → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] (Site (SequenceAverages.N0 T) → Mat))
    (ωT3 : IT → RWalk hD RW) (W3 : IT → Config N (SequenceAverages.N0 T) → Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
    (ωPP : IPP → RWalk hD RW) (KPP : IPP → Quad T N → (Site (SequenceAverages.N0 T) → Mat) →L[ℂ] (Site (SequenceAverages.N0 T) → Mat))
    (ωGW : IGW → RWalk hD RW) (KGW : IGW → Quad T N → (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)) →L[ℂ] Form1 N (SequenceAverages.N0 T))
    (ωTc ωUc : DCube hD → RWalk hD RW) : Prop :=
  let 𝔔 := QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β
  let 𝔔' := QGam' (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam'
  let D := (T).ef ⁻¹' ΩD
  let E := LBond T → Mat
  let F1 := Form1 N (SequenceAverages.N0 T)
  let E3x := Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)
  let R := restrS S n Sb
  let good := fun Φ : Quad T N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G T ΩD aw Φ.U ∧
    (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
  let goodσ := fun (Φ : Quad T N) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) =>
    σ.Vref = Vq (hS S) S.mT S.k Φ.U n ∧ (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n)
  let Gv := fun Φ : Quad T N => GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (aC_ne T)
  let G1 := fun Φ : Quad T N => g1D hG D Φ
  -- the families of (i), (ii) (`useFams`)
  let ωGr := fun ι => (ωG ι).lift hRW2
  let KGr := fun (ι : IG) (Φ : Quad T N) => KG ι Φ.reset
  let P : USEIn (N := N) mw hmw hC hD RW RX := ⟨hRW2, hRXW, γb, KQ, KQs, IG, ωG, KG, IPd, ωPd, KPd, IW, ωW, KW, IR, ωR, KR, ID, ωDf,
    KDf, IL, ωL, KL, IT, ωT3, W3, IPP, ωPP, KPP, IGW, ωGW, KGW, ωTc, ωUc⟩
  let F := useFams mw hmw hC hG Sb P
  let ωO := F.ωO
  let KO := F.KO
  let ωO' := F.ωO'
  let KO' := F.KO'
  let I := F.I
  let ω := F.ω
  let Kf := F.K
  -- the family of `(x + Γ_S(𝐔, 0))^{-1}` of `lem:unit-inverse-walks`(iv)
  ∀ (J₀ : Type) (ω₀ : J₀ → RWalk hD RW) (b₀ : J₀ → ℝ) (K₀ : ℝ → J₀ → Quad T N → E →L[ℂ] E),
    (∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind T) (dataKind T) 𝔔' CinvU 0 (θU / 8) ω₀ b₀ (K₀ x)) →
    (∀ j Φ, ContinuousOn (fun x => K₀ x j Φ) (Set.Icc 0 γr)) →
    (∀ Φ, Admissible hD RW 𝔔' Set.univ Φ → WalkConfig G T ΩD aw Φ.U → ∀ σ, goodσ Φ σ →
      ∀ x ∈ Set.Icc (0 : ℝ) γr, ∃ Inv : E →L[ℂ] E, Inv = R.comp (Inv.comp R) ∧
        (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
          ((x : ℂ) • R + GammaS hG S n ΩD Φ.U 0 σ Sb) (Inv μ) = R μ ∧
          Inv (((x : ℂ) • R + GammaS hG S n ΩD Φ.U 0 σ Sb) μ) = R μ) ∧
        IsWalkExpansion (K₀ x) Φ Inv) →
  -- the family of (iii): the terms of `(x + Γ_S(𝐔, 0))^{-1}` and their products with the chains of `-Γ'·(⋯)`
  let ωS := serW (prodW ω ω₀)
  let Kx := fun x : ℝ => Sum.elim (K₀ x) (prodK (ω := ω₀) (ω' := ωS) (K₀ x)
    (serK (ω := prodW ω ω₀) (prodK (ω := ω) (ω' := ω₀) (fun ι Φ => -Kf ι Φ) (K₀ x))))
  -- (i)
  (∃ (bO : F.IO → ℝ) (bO' : F.IO' → ℝ),
    IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 (CI * γ) 1 δI ωO bO KO ∧
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 (CI * γ) 1 δI ωO' bO' KO' ∧
    (∃ b : IG ⊕ F.IO → ℝ, IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 CI 1 δI (Sum.elim ωGr ωO) b
      (Sum.elim KGr KO)) ∧
    (∃ b : IGW ⊕ F.IO' → ℝ, IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CI 1 δI (Sum.elim ωGW ωO') b
      (Sum.elim KGW KO')) ∧
    ∀ Φ, good Φ →
      IsUnit (ckern (piF1 hG D) (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 D (aC_ne T) -
        deltaPiD hG D Φ - pcalTD hG D Φ ∘ₗ delta2D hG D Φ ∘ₗ pcalD hG D Φ)) ∧
      IsWalkExpansion KGr Φ (LinearMap.toContinuousLinearMap (Gv Φ)) ∧
      IsWalkExpansion KGW Φ (LinearMap.toContinuousLinearMap (Gv Φ ∘ₗ fSource Φ.U)) ∧
      IsWalkExpansion KO Φ (LinearMap.toContinuousLinearMap (G1 Φ - Gv Φ)) ∧
      IsWalkExpansion KO' Φ (LinearMap.toContinuousLinearMap ((G1 Φ - Gv Φ) ∘ₗ fSource Φ.U))) ∧
  -- (ii)
  (∃ b : I → ℝ,
    IsWalkFamily G (dataKind T) (dataKind T) 𝔔 (CI * γ) 0 δI ω b Kf ∧
    (∀ ι Φ, R.comp (Kf ι Φ) = Kf ι Φ ∧ (Kf ι Φ).comp R = Kf ι Φ) ∧
    (∀ ι Φ, PresLie G (Kf ι Φ)) ∧
    ∀ Φ, good Φ → ∀ σ, goodσ Φ σ →
      IsWalkExpansion Kf Φ (GammaS hG S n ΩD Φ.U Φ.J σ Sb - GammaS hG S n ΩD Φ.U 0 σ Sb) ∧
      ‖GammaS hG S n ΩD Φ.U Φ.J σ Sb - GammaS hG S n ΩD Φ.U 0 σ Sb‖ ≤ 1 / 2) ∧
  -- (iii)
  ∃ b : J₀ ⊕ ProdIdx ω₀ ωS → ℝ,
    (∀ x ∈ Set.Icc (0 : ℝ) γr, IsWalkFamily G (dataKind T) (dataKind T) 𝔔 (2 * CinvU) 0 δI
      (Sum.elim ω₀ (prodW ω₀ ωS)) b (Kx x)) ∧
    (∀ j Φ, ContinuousOn (fun x => Kx x j Φ) (Set.Icc 0 γr)) ∧
    ((∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ j Φ, PresLie G (K₀ x j Φ)) →
      ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ j Φ, PresLie G (Kx x j Φ)) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) γr, ∀ Φ, good Φ → ∀ σ, goodσ Φ σ → ∃ Inv : E →L[ℂ] E, Inv = R.comp (Inv.comp R) ∧
      (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
        ((x : ℂ) • R + GammaS hG S n ΩD Φ.U Φ.J σ Sb) (Inv μ) = R μ ∧
        Inv (((x : ℂ) • R + GammaS hG S n ΩD Φ.U Φ.J σ Sb) μ) = R μ) ∧
      IsWalkExpansion (Kx x) Φ Inv

/-- **The numbers of `lem:unit-second-entry` on one walk sequence**: the constants of the families and the
conditions on them. -/
def USENum (RW : ℕ) (δ₀ θΓ Cinv Clf Cπ KC2 γ Bw δu θR BD BL Bt BPP BC BF Cq K BTc BUc θU CinvU CI : ℝ) : Prop :=
    let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
    let N2 := countN2 (T).L RW
    let CXinv₀ := Cinv * (1 + ((T).toContSeq).c1 (1 / 4) (δD / 4))
    let CT₀ := ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 3) * ((T).toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * ((T).L : ℝ) ^ 3 * N2 ^ 2 * CXinv₀ * Clf * Cπ
    let CΔs := 48 * N * KC2 * cse T * ((T).L : ℝ) ^ 6 * ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 4) *
      Real.exp ((2 * (2 + 16 * ((T).L : ℝ)) + (4 + 16 * ((T).L : ℝ))) / 4)
    let BD2 := CΔs * CT₀ * γ
    let BG := 2 * Bw
    let BGP := gptB T N RW (32 * δu) Bt BPP BC BG BF
    let BPc := 1 + ((T).toContSeq).c1 (1 / 4) (2 * δu) * ((T).L : ℝ) * N2 * BD * BL
    let θ₁ := useTheta T RW δu θR BGP BD2 BPc
    let BO := ((T).toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * (T).L * N2 * (2 * θ₁) * BG
    let BO' := ((T).toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * (T).L * N2 * (2 * θ₁) * BF
    let δ₀' := 2 ^ 14 * δu
    let δD' := min (θΓ / 8) (δ₀' / 2 ^ 18 / 4)
    let θZ := ((T).toContSeq).c1 (1 / 4) (δ₀' / 2 ^ 18 / 2) * ((T).L : ℝ) ^ (1 : ℤ).natAbs * N2 * Clf *
      (((T).toContSeq).c1 (1 / 4) (δ₀' / 2 ^ 18) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * BO * Clf)
    let θZY := ((T).toContSeq).c1 (1 / 4) δD' * ((T).L : ℝ) ^ 2 * N2 * Cinv * θZ
    let BI := ((T).toContSeq).c1 (1 / 4) (δD' / 4) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * Cinv * (2 * θZY)
    let CXinv := Cinv * (1 + ((T).toContSeq).c1 (1 / 4) (δD' / 4))
    let CT' := ((T).toContSeq).c1 (1 / 4) (δD' / 2 ^ 3) * ((T).toContSeq).c1 (1 / 4) (δ₀' / 2 ^ 18) * ((T).L : ℝ) ^ 3 * N2 ^ 2 * CXinv * Clf *
      (BF + BO')
    let δT := δD' / 2 ^ 4
    let E0 := Real.exp ((2 * (12 * ((T).L : ℝ) ^ 4) + 12 * ((T).L : ℝ) ^ 4) / 4)
    let Cj := N * (16 * (Cq * K * (cse T * γ * ((T).L : ℝ) ^ 12 * ((T).toContSeq).c1 (1 / 4) δT * E0)))
    let C := (2 + Real.sqrt N) * 1 *
      (((T).toContSeq).c1 (1 / 4) (δT / 4 / 2) * N2 * BTc *
        (((T).toContSeq).c1 (1 / 4) (δT / 4) * N2 * ((S.L : ℝ) ^ 2 * (2 + Real.sqrt N) * BI + Cj * CT') * BUc))
    let δ3 := min (δT / 4 / 2 / 2) (θU / 8)
    ((T).toContSeq).c1 (1 / 2) (δu / 2 ^ 3) * N2 * θ₁ ≤ 1 / 2 ∧
    BO ≤ CI * γ ∧ BO' ≤ CI * γ ∧ BG + BO ≤ CI ∧ BF + BO' ≤ CI ∧
    ((T).toContSeq).c1 (1 / 2) (δD' / 4) * N2 * (((T).toContSeq).c1 (1 / 4) δD' * ((T).L : ℝ) ^ 2 * N2 * Cinv *
      (((T).toContSeq).c1 (1 / 4) (δ₀' / 2 ^ 18 / 2) * ((T).L : ℝ) ^ (1 : ℤ).natAbs * N2 * Clf *
        (((T).toContSeq).c1 (1 / 4) (δ₀' / 2 ^ 18) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * BO * Clf))) ≤ 1 / 2 ∧
    C ≤ CI * γ ∧ countND RW * C * (4 * ((T).toContSeq).c1 (1 / 2) (2 * (δT / 4 / 2 / 2))) ≤ 1 / 2 ∧
    ((T).toContSeq).c1 (1 / 2) (δ3 / 2 / 2) * N2 * (((T).toContSeq).c1 (1 / 4) δ3 * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * C * CinvU) ≤ 1 / 2 ∧
    ((T).toContSeq).c1 (1 / 4) (δ3 / 2 / 2) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * CinvU *
      (2 * (((T).toContSeq).c1 (1 / 4) δ3 * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * C * CinvU)) ≤ CinvU

open Classical in
/-- **`lem:unit-second-entry` on one walk sequence.** -/
theorem use_perS_T {G : GaugeGroup N} (hG : G.LieInput) {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} (hD : GridDirichlet T hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (h28 : 28 ≤ (T).L)
    (hsep : 27 * ((20 + 2 * RW) * (T).L) ≤ (T).R) (hLT : 10 < (T).L ^ (T).mT) (hM3 : 3 ≤ (T).mM)
    (hn : ∀ l, 4 * SequenceAverages.hS (T) + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS (T)) (T).mT (T).k l)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {ccube cE γ γb δ₀ θΓ aw Clf Bw Cinv Cπ KC2 : ℝ} (hγ : 0 ≤ γ) (hδ₀ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hθΓ : 0 < θΓ)
    (hθδ : θΓ ≤ 2 * δ₀) (hClf : 0 ≤ Clf) (hBw : 0 ≤ Bw) (hCinv0 : 0 ≤ Cinv) (hCπ : 0 ≤ Cπ) (hKC2 : 0 ≤ KC2)
    (hFr : FrameProviderD G hD ccube)
    (hQlie : ∀ Φ : Quad T N, WalkConfig G T ΩD aw Φ.U → ∀ (x : Form1 N (SequenceAverages.N0 T)) (c : LBond T),
      Qseq T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U (piF1 hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) x) c ∈ G.lieC)
    {bQ bQs : DCube hD → ℝ} {KQ : DCube hD → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] (LBond T → Mat)}
    {KQs : DCube hD → Quad T N → (LBond T → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    {hRW2 : 2 ≤ RW} {hRXW : RX ≤ RW} {IG IPd IW : Type} {ωG : IG → RWalk hD 2}
    {KG : IG → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T)} {ωPd : IPd → RWalk hD RW}
    {KPd : IPd → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T)} {ωW : IW → RWalk hD RW}
    {KW : IW → Quad T N → (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T)) →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hX : USEX mw hmw hC hG hD hRW2 hRXW β ccube cE γ γb δ₀ θΓ aw Clf Bw Cinv Cπ KC2 bQ bQs KQ KQs ωG KG ωPd KPd ωW KW)
    -- the old sequence and the walk sequence
    (hnk : n < S.k) (hR2 : 2 * S.L ≤ (T).R) (hRMw : 2 * (S.L : ℝ) ≤ (((T).R * S.L ^ mw : ℕ) : ℝ))
    (hML : S.L ^ 3 ≤ S.L ^ mw) (hRL : 16 * (T).L ≤ (T).R) (hRMT : 2 * ((T).L : ℝ) ≤ (((T).R * (T).L ^ (T).mM : ℕ) : ℝ))
    {cGam cGam' : ℝ} (hRW0 : RW ≠ 0) (hRWX : RW ≠ RX)
    -- (i): the rate `δ_u` and the families of the earlier lemmata on `𝔔_X`
    {δu : ℝ} (hδu : 0 < δu) (hLu : LargeFor (S := T) (32 * δu))
    (hδuD : δu ≤ min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 4 / 4) (hδuG : 2 * δu ≤ δ₀ / 4)
    (hKu : ∀ Φ : Quad T N, WalkConfig G T ΩD aw Φ.U →
      IsUnit (ckern (piF1 hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD)) (DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) (aC_ne T))))
    (hcfg : ∀ Φ : Quad T N, WalkConfig G T ΩD aw Φ.U → (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB (T).toDomSeq, ∀ x ∈ Blk (T).toDomSeq (((T).toDomSeq).sc y) y, Wf T Φ.U y x ∈ G.complexified) ∧
      IsUnit (CompressedInverse.ckern (piD ((T).ef ⁻¹' ΩD)) (DeltaS (T).toDomSeq Φ.U (Wf T Φ.U))))
    -- the averages are twice differentiable at the bonds of `Ω_D`
    (hS2 : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → ∀ c ∈ retainedLayerBonds T ΩD,
      ContDiffAt ℂ 2 (remMap T (fun _ => True) (fun W => LogM (W : Mat)) Φ.U c) 0)
    {θR BD BL Bt BPP BC BF : ℝ} (hθR : 0 ≤ θR) (hBD : 0 ≤ BD) (hBL : 0 ≤ BL) (hBt : 0 ≤ Bt) (hBPP : 0 ≤ BPP)
    (hBC : 0 ≤ BC) (hBF : 0 ≤ BF)
    {IR : Type} {ωR : IR → RWalk hD RW} {bR : IR → ℝ} {KR : IR → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hRfam : IsWalkFamily G (fieldKind1 β) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) θR 0 δu ωR bR KR)
    (eRfam : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T ΩD aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → ∃ Rop : Form1 N (SequenceAverages.N0 T) →L[ℂ] Form1 N (SequenceAverages.N0 T), IsWalkExpansion KR Φ Rop ∧
      ∀ A, piF1 hG ((T).ef ⁻¹' ΩD) A = A → Rop A = gvD hG ΩD Φ (deltaPiD hG ((T).ef ⁻¹' ΩD) Φ A))
    {ID IL : Type} {ωDf : ID → RWalk hD RW} {bDf : ID → ℝ} {KDf : ID → Quad T N → (Site (SequenceAverages.N0 T) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    {ωL : IL → RWalk hD RW} {bL : IL → ℝ} {KL : IL → Quad T N → Form1 N (SequenceAverages.N0 T) →L[ℂ] (Site (SequenceAverages.N0 T) → Mat)}
    (hDfam : IsWalkFamily G (fieldKind β) sourceKind1 (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) BD 0 (2 * δu) ωDf bDf KDf)
    (eDfam : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T ΩD aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion KDf Φ ((LinearMap.toContinuousLinearMap (D0L (aC T) Φ.U)).comp (sigD0 N hD)))
    (hLfam : IsWalkFamily G (fieldKind1 β) (fieldLapKind β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) BL 1 (2 * δu) ωL bL KL)
    (eLfam : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T ΩD aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion KL Φ (LinearMap.toContinuousLinearMap (lamD hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) Φ)))
    {IT IPP : Type} {ωT3 : IT → RWalk hD RW} (W3 : IT → Config N (SequenceAverages.N0 T) → Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
    {b3 : Fin 4 → IT → ℝ}
    (hT3 : ∀ μ, IsWalkFamily G sourceKind (divKind β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Bt 0 (32 * δu) ωT3 (b3 μ)
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC T • W3 j Φ.U * DbwL T Φ.U μ))))
    (eT3 : ∀ μ (Φ : Quad T N), Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T ΩD aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion
      (fun j Φ => embC (LinearMap.toContinuousLinearMap (aC T • W3 j Φ.U * DbwL T Φ.U μ))) Φ
      (embC (LinearMap.toContinuousLinearMap (aC T • Gp' (T).toDomSeq Φ.U (Wf T Φ.U) (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) * DbwL T Φ.U μ))))
    {ωPP : IPP → RWalk hD RW} {bPP : IPP → ℝ} {KPP : IPP → Quad T N → (Site (SequenceAverages.N0 T) → Mat) →L[ℂ] (Site (SequenceAverages.N0 T) → Mat)}
    (hPPf : IsWalkFamily G sourceKind (fieldKind β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) BPP (-1) (32 * δu) ωPP bPP KPP)
    (ePP : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T ΩD aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion KPP Φ
      (LinearMap.toContinuousLinearMap (PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD))))
    {bCf : {q : Cube T hM hR // (toDomainsDirichlet T hM hR hD).InD q} → ℝ}
    (hCfam : IsWalkFamily G (fieldKind β) (divKind β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) BC 0 (32 * δu) (walkZ hD RW) bCf
      (fun q _ => LinearMap.toContinuousLinearMap (CopL hD q.1)))
    {IGW : Type} {ωGW : IGW → RWalk hD RW} {bGW : IGW → ℝ} {KGW : IGW → Quad T N → E3 →L[ℂ] Form1 N (SequenceAverages.N0 T)}
    (hGWf : IsWalkFamily G (divKind β) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) BF 1 (2 * δu) ωGW bGW KGW)
    (hGWl : ∀ i, (ωGW i).last.2 = 0)
    (eGW : ∀ Φ : Quad T N, Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ → WalkConfig G T ΩD aw Φ.U → (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) → (∀ x, Φ.ψ x ∈ G.lieC) → IsWalkExpansion KGW Φ
      (LinearMap.toContinuousLinearMap (gvD hG ΩD Φ ∘ₗ fSource Φ.U)))
    -- (ii): the rates, the unit maps and the one-cube families on `𝔔_{ΓX}`
    (hLD' : LargeFor (S := T) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4))) (hL0' : LargeFor (S := T) (2 ^ 14 * δu))
    {Cq K : ℝ} (hCq : 0 ≤ Cq) (hK : 0 ≤ K)
    (hUω : ∀ ω : RWalk hD RW,
      (∀ Φ, Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) ω.X Φ → ∀ c : Cc,
        LayerBump.initialFine (oldSeq S n) (lbc hnk c) ∈ enl (S := T) ω.first.1 0 →
        ‖qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) c.1‖ ≤ Cq ∧
        ∀ B B' : Fm, ‖Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) B B'
          (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)‖ ≤
          K * normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B *
            normC (RetainedUnit.cm (hS S) S.mT S.k n c.1) (hS S) c.1.1 B') ∧
      (∀ (U : Config N (SequenceAverages.N0 T))
        (v : Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
          Form1 N (SequenceAverages.N0 T)) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
        (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 T) × Form2 N (SequenceAverages.N0 T) ×
          Form0 N (SequenceAverages.N0 T) × Form1 N (SequenceAverages.N0 T))),
        Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) ω.X (Quad.move U v) → ∀ c : Cc,
        LayerBump.initialFine (oldSeq S n) (lbc hnk c) ∈ enl (S := T) ω.first.1 0 →
        AnalyticAt ℂ (fun w => qinvV S n (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n) c.1) 0 ∧
        ∀ B X : Fm, AnalyticAt ℂ (fun w => Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k (Quad.move U (v + φ w)).U n)
          B X (RetainedUnit.cm (hS S) S.mT S.k n c.1) c.1.1 (hS S)) 0))
    {ωTc ωUc : DCube hD → RWalk hD RW} {BTc BUc : ℝ} (hBTc : 0 ≤ BTc) (hBUc : 0 ≤ BUc)
    (hTc : IsWalkFamily G (dataKind T) (dataKind T) (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) BTc 0 (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4)
      ωTc (fun _ => BTc) (fun q Φ => (hMul (hsq hD q.1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))
    (hUc : IsWalkFamily G (dataKind T) (dataKind T) (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) BUc 0 (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4)
      ωUc (fun _ => BUc) (fun q Φ => (hMul (hsq hD q.1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))))
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (hSb : Sb ⊆ bStarO S n)
    -- (iii)
    {rM γr CinvU θU : ℝ} (hγr : 0 < γr) (hCinvU : 0 ≤ CinvU) (hθU : 0 < θU)
    (hL3 : LargeFor (S := T) (min (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2) (θU / 8)))
    {CI δI : ℝ} (hδI1 : δI ≤ δu / 16)
    (hδI2 : δI ≤ min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2)
    (hδI3 : δI ≤ min (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2) (θU / 8) / 2 / 2 / 2)
    (hnum : USENum (N := N) mw hmw hC RW δ₀ θΓ Cinv Clf Cπ KC2 γ Bw δu θR BD BL Bt BPP BC BF Cq K BTc BUc θU CinvU CI) :
    USEBody mw hmw hC hG hD RW RX ccube cE cGam cGam' γ β aw rM γr CinvU θU CI δI Sb hRW2 hRXW γb KQ KQs ωG KG ωPd KPd ωW KW ωR KR ωDf KDf ωL KL ωT3 W3 ωPP KPP ωGW KGW ωTc ωUc
 := by
  obtain ⟨hθu, h1, h2, h3, h4, hsm', hCI, hhalf, hθ3, hsm3⟩ := hnum
  let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
  let N2 := countN2 (T).L RW
  let CXinv₀ := Cinv * (1 + ((T).toContSeq).c1 (1 / 4) (δD / 4))
  let CT₀ := ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 3) * ((T).toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * ((T).L : ℝ) ^ 3 * N2 ^ 2 * CXinv₀ * Clf * Cπ
  let CΔs := 48 * N * KC2 * cse T * ((T).L : ℝ) ^ 6 * ((T).toContSeq).c1 (1 / 4) (δD / 2 ^ 4) *
    Real.exp ((2 * (2 + 16 * ((T).L : ℝ)) + (4 + 16 * ((T).L : ℝ))) / 4)
  let BD2 := CΔs * CT₀ * γ
  let BG := 2 * Bw
  let BGP := gptB T N RW (32 * δu) Bt BPP BC BG BF
  let BPc := 1 + ((T).toContSeq).c1 (1 / 4) (2 * δu) * ((T).L : ℝ) * N2 * BD * BL
  let θ₁ := useTheta T RW δu θR BGP BD2 BPc
  let BO := ((T).toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * (T).L * N2 * (2 * θ₁) * BG
  let BO' := ((T).toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * (T).L * N2 * (2 * θ₁) * BF
  let δ₀' := 2 ^ 14 * δu
  let δD' := min (θΓ / 8) (δ₀' / 2 ^ 18 / 4)
  let θZ := ((T).toContSeq).c1 (1 / 4) (δ₀' / 2 ^ 18 / 2) * ((T).L : ℝ) ^ (1 : ℤ).natAbs * N2 * Clf *
    (((T).toContSeq).c1 (1 / 4) (δ₀' / 2 ^ 18) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * BO * Clf)
  let θZY := ((T).toContSeq).c1 (1 / 4) δD' * ((T).L : ℝ) ^ 2 * N2 * Cinv * θZ
  let BI := ((T).toContSeq).c1 (1 / 4) (δD' / 4) * ((T).L : ℝ) ^ (0 : ℤ).natAbs * N2 * Cinv * (2 * θZY)
  let CXinv := Cinv * (1 + ((T).toContSeq).c1 (1 / 4) (δD' / 4))
  let CT' := ((T).toContSeq).c1 (1 / 4) (δD' / 2 ^ 3) * ((T).toContSeq).c1 (1 / 4) (δ₀' / 2 ^ 18) * ((T).L : ℝ) ^ 3 * N2 ^ 2 * CXinv * Clf *
    (BF + BO')
  let δT := δD' / 2 ^ 4
  let E0 := Real.exp ((2 * (12 * ((T).L : ℝ) ^ 4) + 12 * ((T).L : ℝ) ^ 4) / 4)
  let Cj := N * (16 * (Cq * K * (cse T * γ * ((T).L : ℝ) ^ 12 * ((T).toContSeq).c1 (1 / 4) δT * E0)))
  let C := (2 + Real.sqrt N) * 1 *
    (((T).toContSeq).c1 (1 / 4) (δT / 4 / 2) * N2 * BTc *
      (((T).toContSeq).c1 (1 / 4) (δT / 4) * N2 * ((S.L : ℝ) ^ 2 * (2 + Real.sqrt N) * BI + Cj * CT') * BUc))
  let δ3 := min (δT / 4 / 2 / 2) (θU / 8)
  delta USEBody
  intro 𝔔 𝔔' D E F1 E3x R good goodσ Gv G1 ωGr₀ KGr₀ P₀ F₀ ωO₀ KO₀ ωO'₀ KO'₀ I₀ ω₀₀ Kf₀
    J₀ ω₀ b₀ K₀ hK₀ hc₀ hI₀ ωS₀ Kx₀
  have sXY : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cE RX q r := fun q r Φ h => qXT_sub_qY q r h
  have sYu : ∀ q r Φ, Φ ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cE RX q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G ccube q r := fun q r Φ h => qY_sub_qu q r h
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := T) β
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := T)
  have dk := dataKind_isBlockNorm (N := N) (walkSeq S n mw hmw hC) (L_le_RM hR)
  obtain ⟨hD2, hd, eQ, hQu, eQs, hQsu, ⟨bGu, hGu, eGu⟩, bY, hindK, hsuppK, hfirstK,
    hKf, hInv⟩ := hX
  have sXG : ∀ q r Φ, Φ ∈ 𝔔 q r → Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r :=
    fun q r Φ h => qGamXT_sub_qXT hRW0 hRWX q r h
  have hgX : ∀ Φ, good Φ → (fun Φ : Quad T N => Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ Φ ∧ WalkConfig G T ΩD aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC) Φ := fun Φ h => ⟨h.1.of_sub sXG, h.2.1, h.2.2.1, h.2.2.2⟩
  have sXu : ∀ q r Φ, Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r →
      Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G ccube q r := fun q r Φ h => sYu q r Φ (sXY q r Φ h)
  have hGX := (hGu.mono_dom sXu).mono_rate sk1.nonneg hδuG
  -- (i)
  obtain ⟨hI, hOfam, hWfam, hWl⟩ := use_i_X mw hmw hC hG hD h28 hsep β (cGam := cGam) (cGam' := cGam') hRW0 hRWX hδu hLu
    hKu hcfg hS2 hn (hD2.mono_rate sk1.nonneg hδuD) hRfam eRfam hDfam eDfam hLfam eLfam W3 hT3 eT3 hPPf ePP hCfam hGX
    (fun Φ h => eGu Φ (h.1.of_sub sXu) h.2.1)
    hGWf hGWl eGW hδI1 hθu h1 h2 h3 h4
  -- the constants of (ii)
  have hBG : 0 ≤ BG := mul_nonneg (by norm_num) hBw
  obtain ⟨hBO, hBO'⟩ := useBO_nonneg T N RW (δu := δu) hθR
    (useBD2_nonneg T N RW (δ₀ := δ₀) (θΓ := θΓ) hCinv0 hClf hCπ hKC2 hγ) hBD hBL hBt hBPP hBC hBG hBF
  -- (ii) and (iii)
  have hQr : δ₀' / 4 ≤ δ₀ / 4 := by
    have hD1 : min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) ≤ δ₀ / 2 ^ 18 / 4 := min_le_right _ _
    have hu : δu ≤ min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 4 / 4 := hδuD
    show 2 ^ 14 * δu / 4 ≤ δ₀ / 4
    linarith only [hD1, hu, hδ₀]
  have sGu : ∀ q r Φ, Φ ∈ 𝔔 q r → Φ ∈ Qu (hM := hM) (hR := hR) (N := N) G ccube q r :=
    fun q r Φ h => sXu q r Φ (sXG q r Φ h)
  obtain ⟨hII, hIII⟩ := use_ii_X (ωQf := walkZ hD RW) (KQf := KQ) (ωFf := uωO mw hmw hC P₀)
    (KFf := uKO mw hmw hC hG P₀) (ωQsf := walkZ hD RW) (KQsf := KQs) (ωW := Sum.elim ωGW (uωO' mw hmw hC P₀))
    (KW := Sum.elim KGW (uKO' mw hmw hC hG P₀)) (ωY := uωY mw hmw hC P₀) (KY := uKY mw hmw hC hG P₀)
    mw hmw hC hD hnk hn hR2 hRMw hML hRL (L_le_RM hR) hM3 hLT hG β hβ0 hβ1 hγ hFr
    (fun q Φ h => qGamXT_sub_qXT hRW0 hRWX q 0 h) (fun q r Φ h => qXT_reset q r Φ (sXG q r Φ h)) h28 hsep hRMT
    (P := good) (fun Φ h => h.1) (fun Φ h x c => hQlie Φ h.2.1 x c) (fun Φ h => hd Φ (hgX Φ h))
    (by show (0 : ℝ) < 2 ^ 14 * δu; positivity) hθΓ hCinv0 hClf hBO (add_nonneg hBF hBO') hLD' hL0' hsm'
    ⟨_, ((hQu.mono_dom sGu).mono_rate fk1.nonneg hQr), fun Φ h => eQ Φ (h.1.of_sub sGu)⟩
    (hOfam.congr rfl rfl (by show δu / 16 = 2 ^ 14 * δu / 2 ^ 18; ring) fun _ _ => rfl)
    ⟨_, ((hQsu.mono_dom sGu).mono_rate dk.nonneg hQr), fun Φ h => eQs Φ (h.1.of_sub sGu)⟩
    (hWfam.congr rfl rfl (by show δu / 16 = 2 ^ 14 * δu / 2 ^ 18; ring) fun _ _ => rfl) hWl
    hKf hindK (fun Φ h => hInv Φ (h.1.of_sub (fun q r Φ h => sXY q r Φ (sXG q r Φ h))) h.2.1)
    hsuppK (fun κ => Or.inr (hfirstK κ)) hCq hK hUω hBTc hBUc hTc hUc Sb hSb
    (fun q r Φ h => qGamXT_sub_qGam' q r h) (fun Φ h => h.2.1) hγr hCinvU hθU ω₀ b₀ K₀ hK₀ hc₀ hI₀ hδI2 hδI3
    (by linarith only [hθδ, hδ1]) hL3 hCI hhalf hθ3 hsm3
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨bO, bO', f1, f2, f3, f4, f5⟩ := hI
    refine ⟨bO, bO', f1, f2, f3, f4, fun Φ hΦ => ?_⟩
    obtain ⟨u1, u2, u3, u4, u5⟩ := f5 Φ hΦ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show D = (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) from rfl]
      exact u1
    · exact u2
    · exact u3
    · rw [show G1 Φ = g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) Φ from rfl]
      exact u4
    · rw [show G1 Φ = g1D hG (SeqDom.ef (walkSeq S n mw hmw hC) ⁻¹' ΩD) Φ from rfl]
      exact u5
  · exact hII
  · exact hIII

end WalkFamilies
end CoreLean

end
