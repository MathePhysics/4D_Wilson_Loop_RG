module

public import CoreLean.ParamFinalD
public import CoreLean.ParamFinalF
public import CoreLean.ParamFinalG

@[expose] public section

/-!
# `prop:parameter-field`(ii)–(viii) at given constants

`pf_conclusions`: the conclusions `PFConclusions` at a quadruple, from the relations between the constants of the triple
which the choice of `c₁₂` gives (`pf_consts`), by the parts proved before: (ii) `pf_ops_good0`, `param_block_bound`,
`pf_ops_analyticAt`; (iii) `paramFieldSrc_lipschitz`, `paramField_analyticAt`; (iv) `paramField_local`; (v)
`yNorm_le_response`, `layerNorm_le_sum`; (vi) `paramField_covariant`; (vii) `paramFieldSrc_zero`,
`response_le_of_yNorm`, `paramFieldSrc_analyticAt`, `paramFieldSrc_local`, `paramFieldSrc_covariant`; (viii)
`pf_green_source_decay`, `yNorm_le_blockNorm`, `pf_transpose_bound`, `pf_QT_bound`. The sizes of the data of the triple
are those of `pf_sizes`.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

variable {G : GaugeGroup N} (hG : G.LieInput) (h4L : 4 < S.L) (hM3 : 3 ≤ S.mM)
  (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM4 : 4 * (S.L : ℝ) + 2 < ((S.R * S.L ^ S.mM : ℕ) : ℝ))
  {m n : ℕ} (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
  (hmn : m + n ≤ S.mT + S.k) {Yc : Set (Tor (ellT S.L S.mT))} {κp : ℝ} (hκp : 0 ≤ κp) {β : ℝ} (hβ : 0 ≤ β)
  {B δ θ : ℝ} (hδ : 0 < δ) (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m)
  (hlog : 4 * 3 * Real.log S.L ≤ δ / 2 * ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hr : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hθ0 : 0 ≤ θ)
  (hθ : θ ≤ δ / 2 / 2) {ccube cE γ : ℝ} {RX : ℕ}
  (h12 : 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ)) (h10 : 10 < S.L ^ S.mT) (hc0 : 0 ≤ ccube)
  {IH : Type} {ωH : IH → RWalk hD RW} {bH : IH → ℝ} {KH : IH → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  (hHf : IsWalkFamily G (dataKind S) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    B (-1) δ ωH bH KH)
  (hHL : LieValued G KH) (hHV : ∀ i Φ f μ x, x ∉ enl (ωH i).first.1 0 → KH i Φ f μ x = 0)
  (hHr : ∀ i, (ωH i).first.2 = 0)
  {I0 : Type} {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  (h0f : IsWalkFamily G (dataKind S) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    B (-1) δ ω0 b0 K0)
  (h0L : LieValued G K0) (h0V : ∀ i Φ f μ x, x ∉ enl (ω0 i).first.1 0 → K0 i Φ f μ x = 0)
  (h0r : ∀ i, (ω0 i).first.2 = 0)
  {IT : Type} {ωT : IT → RWalk hD RW} {bT : IT → ℝ} {KT : IT → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  (hTf : IsWalkFamily G (divKind β) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    B 1 δ ωT bT KT)
  (hTL : LieValued G KT) (hTV : ∀ i Φ f μ x, x ∉ enl (ωT i).first.1 0 → KT i Φ f μ x = 0)
  (hTr : ∀ i, (ωT i).first.2 = 0) (hTl : ∀ i, (ωT i).last.2 = 0)
  (hTfac : ∃ K' : IT → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S), (∀ i Φ, KT i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap
      (fSource Φ.U))) ∧ ∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
        (∀ μ x, x ∈ enl (ωT i).last.1 0 → x ∈ bondsOf Ω μ) →
          (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ)

include hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r
  hTf hTL hTV hTr hTl hTfac


/-- **`prop:parameter-field`(ii)–(viii) at given constants**: if the constants of the triple satisfy the relations of
the choice of `c₁₂` (`pf_consts`, with `B' ≤ ke^{16κ₁}`, `a₅ ≥ c_Tr B'^{-3}`, `C₇ ≤ C_Tr B'^7`, `D = k⁷c₁₂` below the
number of `pf_D₀`), `γe^{112κ₁} ≤ c₁₂`, and `C₁₉` dominates the constants found, then the conclusions hold. -/
theorem pf_conclusions (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
    (hloc : IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β))
    {cPair cAvg c₆ BT B' c₄ κ κ' a₅ C₇ : ℝ}
    (hinst : TripleSetInst hG S.L β θ cPair cAvg c₆ BT B' c₄ κ κ' a₅ C₇) (hBpos : 0 < B)
    (hBT : (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) (δ / 2) * (Real.exp (16 * κp) * countND RW * B) *
        (Real.exp (16 * S.L * ccube) + 2)) ≤ BT)
    (P : RetainedPropagatorCorollaryParameters S.L) {θb ϱ : ℝ}
    (hGeo : RetainedTripleSetGeometry (Set.univ : Set Torus) P θb ϱ θ) (hPm : P.size.m₁ ≤ S.mM)
    (hR' : 12 * S.L ≤ S.R) (hc512 : ccube ≤ 1 / 512) (hc2 : 32 * (S.L : ℝ) ^ 2 * ccube ≤ 1)
    (hcP1 : 10 * (S.L : ℝ) ^ 2 * ccube ≤ cPair) (hcP2 : (S.L : ℝ) ^ 2 * ccube ≤ cPair)
    (hcA1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cAvg) (hcA2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cAvg)
    (hc6 : Real.sqrt N * (10 * (S.L : ℝ) ^ 2 * ccube) + 10 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * ccube) ≤
      c₆ / (S.L : ℝ) ^ 2)
    (hγ0 : 0 ≤ γ) (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B')
    {cL cJ rJ : ℝ} (hLev : PFLevelConsts G S.L cL) (hRow : PFRowConsts G S.L cJ rJ) (hrJ : 0 < rJ)
    (hcL1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cL) (hcL2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cL)
    (hcJ1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cJ) (hcJ2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cJ)
    (hθe : θ = δ / 4)
    {k cTr CTr c₁₂ C₁₉ : ℝ} (hBT1 : 1 ≤ BT) (hBB : BT ≤ B') (hB'k : B' ≤ k * Real.exp (16 * κp))
    (hcTr : 0 < cTr) (ha5 : cTr / B' ^ 3 ≤ a₅) (hCTr : 0 < CTr) (hC7 : C₇ ≤ CTr * B' ^ 7) (hC71 : 1 ≤ C₇)
    (hc₁₂ : 0 ≤ c₁₂)
    (g1 : 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * CTr * (k ^ 7 * c₁₂) ≤ 1)
    (g1' : 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * (k ^ 7 * c₁₂) ≤ 1)
    (g2 : 192 * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) + 1) * (k ^ 7 * c₁₂) ≤ cTr)
    (g3 : 64 * CTr * (k ^ 7 * c₁₂) ^ 2 ≤ cTr)
    (g5 : 64 * (S.L : ℝ) * (6 * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β)) * (k ^ 7 * c₁₂) + 2 * (k ^ 7 * c₁₂) +
      CTr * (k ^ 7 * c₁₂) ^ 2) < rJ)
    (g6 : 64 * (S.L : ℝ) * (4 * (k ^ 7 * c₁₂) + CTr * (k ^ 7 * c₁₂) ^ 2) < rJ)
    (hγE : γ * Real.exp (112 * κp) ≤ c₁₂)
    (hC19a : 2 * (2 + (S.L : ℝ) ^ 2 * Real.exp (θ / 2 * (4 * S.L + 2))) * (CTr * k ^ 7) ≤ C₁₉)
    (hC19b : 2 * (countND RW * B * (S.L : ℝ) ^ 3 * Real.exp (2 * S.L * (δ / 2)) *
      (S.toContSeq).c1 (1 / 4) (δ / 2)) ≤ C₁₉)
    (hC19c : (N : ℝ) * (k * Real.sqrt N * (S.toContSeq).c1 (1 / 4) (δ / 2) *
      (36 + 8 * (S.L : ℝ) ^ 2 * Real.exp (6 * (θ / 2)))) ≤ C₁₉)
    (hC19d : 48 * (N : ℝ) * (S.L : ℝ) ^ 3 ≤ C₁₉) (hC19k : k ≤ C₁₉)
    {cQ : ℝ}
    (hcQ : ∀ (T : SeqDom), hS T = hS S → (∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l) →
      ∀ {j : ℕ} {y : Site (SequenceAverages.N0 T)} {μ : Fin 4}, (j, y, μ) ∈ SFBounds.QB T →
      ∀ {j' : ℕ} {Q : Set (Site (SequenceAverages.N0 T))} {U0 : Config N (SequenceAverages.N0 T)}
        {B : Form1 N (SequenceAverages.N0 T)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ cQ → j ≤ j' + 1 →
      RetainedUnit.SmallWith G T j' Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 T),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      (∀ x, dist (T.ef x) (T.ef y) ≤ 2 * sp T.L T.k j → x ∈ Q) → ∀ A : Form1 N (SequenceAverages.N0 T),
      ‖SFBounds.Qat T U A (j, y, μ)‖ ≤ 2 * (((T.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ b ∈ SFBounds.Bq T j y μ, ‖A b.2 b.1‖)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (hcc : ccube ≤ cQ) :
    PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ := by
  intro σ hσ U t v hv hskew hadm ht Zs s Φ op ℋ ℋs E nb
  -- the numbers of the choice of `c₁₂`
  set Γ := 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) with hΓdef
  set D := k ^ 7 * c₁₂ with hDdef
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hΓ : 0 ≤ Γ := by positivity
  have hB'0 : 0 < B' := lt_of_lt_of_le one_pos (hBT1.trans hBB)
  have hk0 : 0 ≤ k := by
    by_contra hk
    have : k * Real.exp (16 * κp) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hk) (Real.exp_pos _)
    linarith only [this, hB'k, hB'0]
  have hE7 : E = Real.exp (16 * κp) ^ 7 := by
    show Real.exp (112 * κp) = _
    rw [← Real.exp_nat_mul]; ring_nf
  have hpow : ∀ x : ℝ, 0 ≤ x → E * x ≤ c₁₂ → x * B' ^ 7 ≤ D := fun x hx hxE => by
    have h1 : B' ^ 7 ≤ (k * Real.exp (16 * κp)) ^ 7 := pow_le_pow_left₀ hB'0.le hB'k 7
    calc x * B' ^ 7 ≤ x * (k * Real.exp (16 * κp)) ^ 7 := mul_le_mul_of_nonneg_left h1 hx
      _ = k ^ 7 * (E * x) := by rw [hE7]; ring
      _ ≤ k ^ 7 * c₁₂ := mul_le_mul_of_nonneg_left hxE (pow_nonneg hk0 7)
  have hγD : γ * B' ^ 7 ≤ D := by
    have := hpow γ hγ0 (by rw [mul_comm]; exact hγE)
    exact this
  have hD0 : 0 ≤ D := by positivity
  -- the sizes of the data at the quadruple
  obtain ⟨hsA, hsf, hsr⟩ := pf_sizes hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV
    hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hR' hc2 hγ0 hv hskew hadm ht hBpos hBT
  set f₀ := op.green (retainedTripleCompress hG Zs (retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p))) with hf₀def
  set nf := landauFieldNorm Φ.U (fun _ => 1) f₀.val with hnfdef
  have hnf0 : 0 ≤ nf := landauFieldNorm_nonneg _ _ (fun _ => zero_le_one) _
  have nA0 : ∀ 𝔟 : retainedTripleSetRows Zs → Mat, 0 ≤ landauFieldNorm Φ.U (fun _ => 1) (op.H₀ 𝔟).val :=
    fun 𝔟 => landauFieldNorm_nonneg _ _ (fun _ => zero_le_one) _
  -- the conclusions of the choice of `c₁₂` for data with `E‖𝔟‖ ≤ c₁₂`
  have PC : ∀ 𝔟 : retainedTripleSetRows Zs → Mat, (∀ c, 𝔟 c ∈ G.lieC) → E * nb 𝔟 ≤ c₁₂ →
      let nA := landauFieldNorm Φ.U (fun _ => 1) (op.H₀ 𝔟).val
      Γ * γ ≤ min 1 (1 / C₇) ∧ 16 * (B' * nb 𝔟) ≤ a₅ ∧ nA ≤ a₅ / 64 ∧ nf ≤ a₅ / 64 ∧
      2 * nf + C₇ * (Γ * γ * nA + nA ^ 2) ≤ a₅ / 16 ∧
      2 * nf + C₇ * (Γ * γ * nA + nA ^ 2) + nA < min (a₅ / 4) (rJ / (32 * S.L * (1 + BT))) ∧
      (∀ x : ℝ, 0 ≤ x → x * B' ^ 7 ≤ D → x ≤ a₅ / 64) ∧ C₇ * (Γ * γ * nA + nA ^ 2) ≤ a₅ / 32 ∧
      ∀ x : ℝ, 0 ≤ x → x * B' ^ 7 ≤ D →
        2 * x + C₇ * (Γ * γ * nA + nA ^ 2) + nA < min (a₅ / 4) (rJ / (32 * S.L * (1 + BT))) :=
    fun 𝔟 h𝔟 hE => pf_consts hBT1 hBB hcTr ha5 hCTr hC7 hC71 hγ0 hγD (layerNorm_nonneg' Zs 𝔟)
      (hpow _ (layerNorm_nonneg' Zs 𝔟) hE) (nA0 𝔟) (hsA 𝔟 h𝔟) hnf0 hsf hΓ hL0 hD0 g1 g1' g2 g3 g5 g6
  have hz0L : ∀ c : retainedTripleSetRows Zs, (0 : retainedTripleSetRows Zs → Mat) c ∈ G.lieC :=
    fun c => (G.lieCSubmodule hG).zero_mem
  have hnb0 : nb 0 = 0 := layerNorm_zero' Zs _
  have hE0 : E * nb 0 ≤ c₁₂ := by rw [hnb0, mul_zero]; exact hc₁₂
  obtain ⟨hγC, -, -, -, -, -, -, -, -⟩ := PC 0 hz0L hE0
  have hC70 : 0 ≤ C₇ := zero_le_one.trans hC71
  have hEk : C₇ ≤ CTr * k ^ 7 * E := by
    have h1 : B' ^ 7 ≤ (k * Real.exp (16 * κp)) ^ 7 := pow_le_pow_left₀ hB'0.le hB'k 7
    calc C₇ ≤ CTr * B' ^ 7 := hC7
      _ ≤ CTr * (k * Real.exp (16 * κp)) ^ 7 := mul_le_mul_of_nonneg_left h1 hCTr.le
      _ = CTr * k ^ 7 * E := by rw [hE7]; ring
  have hX0 : 0 ≤ (S.L : ℝ) ^ 2 * Real.exp (θ / 2 * (4 * S.L + 2)) := by positivity
  have hCk : 4 * (CTr * k ^ 7) ≤ C₁₉ := by
    have h := hC19a
    have hck : 0 ≤ CTr * k ^ 7 := by positivity
    nlinarith only [h, hX0, hck]
  have hE0' : 0 < E := Real.exp_pos _
  have hw1 : landauWeightOfRate (θ / 2) (fun _ : Bp S => (1 : ℝ)) := WalkLocal.one_weightOfRate S (by linarith only [hθ0] : (0 : ℝ) ≤ θ / 2)
  have hgood0 : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (τ : W →L[ℂ] (σ → ℂ)) (φ : W →L[ℂ] Q4),
      pfGood (hD := hD) (RW := RW) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) m n Yc σ κp U t v τ φ 0 :=
    fun τ φ => ⟨by simpa only [map_zero, add_zero] using hadm, by simpa only [map_zero, add_zero] using ht⟩
  -- the operators
  obtain ⟨hH1, hH01, hg1, hOps⟩ := pf_ops_good0 hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12
    h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm ht hBpos hBT
  have hpos : 0 < piSide (S := S) m n := by
    have := S.Lpos
    exact mul_pos (by positivity) (Lattices.sp_pos (k := S.k) S.Lpos n)
  obtain ⟨hs, hs0⟩ := pf_params (m := m) (n := n) (Yc := Yc) (κp := κp) ht
  have hX : ∀ {I : Type} (ω : I → RWalk hD RW) ι, walkParam m n Yc s (ω ι) ≠ 0 →
      (ω ι).X ⊆ YSigma (S := S) m n Yc σ := fun ω ι h => X_sub_YSigma_of_ne hmn hpos hs0 (ω ι) h
  have hpw : ∀ {I : Type} (ω : I → RWalk hD RW) ι y y', ‖walkParam (S := S) m n Yc s (ω ι)‖ ≤
      Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y') := fun ω ι y y' =>
    parameter_walks_T hD h4L hMw hn hmn Yc s hκp hδ hδM hs (ω ι) y y'
  have dk := dataKind_isBlockNorm (N := N) S (CoreLean.WalkFamilies.L_le_RM hR)
  have fk := fieldKind1_isBlockNorm (N := N) (S := S) β
  have dvk := divKind_isBlockNorm (N := N) (S := S) β
  have hbH := (param_block_bound hsep hHf dk fk dataKind_isSeminormKind (fieldKind1_isSeminormKind β) hδ (hpw ωH)
    (show ParamDefined (S := S) m n Yc (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ωH s _
      (Quad.move U v) from ⟨hadm, hX ωH⟩)).2
  have hbH0 := (param_block_bound hsep h0f dk fk dataKind_isSeminormKind (fieldKind1_isSeminormKind β) hδ (hpw ω0)
    (show ParamDefined (S := S) m n Yc (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ω0 s _
      (Quad.move U v) from ⟨hadm, hX ω0⟩)).2
  have hbT := (param_block_bound hsep hTf dvk fk (divKind_isSeminormKind β) (fieldKind1_isSeminormKind β) hδ
    (hpw ωT) (show ParamDefined (S := S) m n Yc (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ωT s _
      (Quad.move U v) from ⟨hadm, hX ωT⟩)).2
  -- the sizes at `𝔟 = 0`
  obtain ⟨-, hbn00, hA00, hf00, -, -, -, -, -⟩ := PC 0 hz0L hE0
  have hbn0 : B' * nb 0 ≤ a₅ := by
    have h := mul_nonneg hB'0.le (layerNorm_nonneg' Zs (0 : retainedTripleSetRows Zs → Mat)); linarith only [hbn00, h]
  have hA0' : landauFieldNorm Φ.U (fun _ => 1) (op.H₀ 0).val < a₅ := by linarith only [hA00, ha₅]
  have hf0' : nf < a₅ / 4 := by linarith only [hf00, ha₅]
  -- the radius `ρ` of the covariance
  have hρ : min (a₅ / 4) (rJ / (32 * S.L * (1 + BT))) ≤ retainedLinearisingRadius S.L c₄ κ κ' B' / 16 :=
    (min_le_left _ _).trans (by linarith only [h4])
  have hρr : (S.L : ℝ) * ((1 + BT) * min (a₅ / 4) (rJ / (32 * S.L * (1 + BT)))) < rJ / 16 := by
    have hpos : 0 < 32 * (S.L : ℝ) * (1 + BT) := by positivity
    have h := mul_le_mul_of_nonneg_left (min_le_right (a₅ / 4) (rJ / (32 * S.L * (1 + BT)))) hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at h
    have e : (S.L : ℝ) * ((1 + BT) * min (a₅ / 4) (rJ / (32 * S.L * (1 + BT)))) =
        32 * S.L * (1 + BT) * min (a₅ / 4) (rJ / (32 * S.L * (1 + BT))) / 32 := by ring
    rw [e]; linarith only [h, hrJ]
  refine ⟨⟨hH1, hH01, hg1, hbH, hbH0, hbT, fun W _ _ τ φ hvw => ?_⟩, fun 𝔟 h𝔟 hE => ⟨fun μ x hx => ?_, ?_⟩,
    fun W _ _ _ τ φ χ hvw hskw 𝔟 h𝔟 hE => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pf_ops_analyticAt hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV
      hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hσ hvw (hgood0 τ φ)
  · by_contra h
    exact hx (space_ne_zero_mem (ℋ 𝔟) h)
  · obtain ⟨-, hbn, hA, hf, -, -, -, -, -⟩ := PC 𝔟 h𝔟 hE
    have hbn' : B' * nb 𝔟 ≤ a₅ := by
      have h := mul_nonneg hB'0.le (layerNorm_nonneg' Zs 𝔟); linarith only [hbn, h]
    have h := paramFieldSrc_lipschitz hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf
      hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2 hcP1
      hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv hskew hadm ht ha₅ h4 hB'0.le hC70 hw1 h𝔟 hz0L hbn' hbn0 (by linarith only [hA, ha₅]) hA0' (𝔣 := f₀) (𝔣' := f₀) hf0' hf0'
    rw [sub_self, Submodule.coe_zero, CoreLean.RetainedVariational.background_triple_zero_norm _ _ (fun _ => one_pos), add_zero,
      sub_zero] at h
    have h' := (retainedTripleResponseNorm_field_le _ _ (fun _ => one_pos) β _).trans h
    have hnb := layerNorm_nonneg' Zs 𝔟
    calc landauFieldNorm Φ.U (fun _ => 1) ((ℋ 𝔟).val - (ℋ 0).val) ≤ C₇ * nb 𝔟 := h'
      _ ≤ CTr * k ^ 7 * E * nb 𝔟 := mul_le_mul_of_nonneg_right hEk hnb
      _ ≤ C₁₉ * E * nb 𝔟 := by
          have hck : CTr * k ^ 7 ≤ C₁₉ := by
            have : 0 ≤ CTr * k ^ 7 := by positivity
            linarith only [hCk, this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hck hE0'.le) hnb
  · obtain ⟨-, hbn, hA, hf, h5, -, -, -, -⟩ := PC 𝔟 h𝔟 hE
    have hbn' : B' * nb 𝔟 ≤ a₅ := by
      have h := mul_nonneg hB'0.le (layerNorm_nonneg' Zs 𝔟); linarith only [hbn, h]
    exact paramField_analyticAt hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL
      hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT ha₅ h4 P hGeo hPm hR' hc512
      hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hvw hskw (hgood0 τ φ) (χ := χ) h𝔟 hbn' (by linarith only [hA, ha₅])
      (by linarith only [hf, ha₅]) (by linarith only [h5, hA, ha₅])
  · -- (iv) the locality
    intro C U' t' v' hv' hskew' hadm' ht' hsplit hΦ hsc 𝔟 𝔟' h𝔟 h𝔟' hE hE' h𝔟r
    obtain ⟨hsA', hsf', -⟩ := pf_sizes hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL
      hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hR' hc2 hγ0 hv' hskew' hadm' ht' hBpos hBT
    obtain ⟨-, -, hA, hf, -, -, -, -, -⟩ := PC 𝔟 h𝔟 hE
    obtain ⟨-, -, hA', hf', -, -, -, -, -⟩ := pf_consts hBT1 hBB hcTr ha5 hCTr hC7 hC71 hγ0 hγD
      (layerNorm_nonneg' Zs 𝔟') (hpow _ (layerNorm_nonneg' Zs 𝔟') hE')
      (landauFieldNorm_nonneg _ _ (fun _ => zero_le_one) _) (hsA' 𝔟' h𝔟')
      (landauFieldNorm_nonneg _ _ (fun _ => zero_le_one) _) hsf' hΓ hL0 hD0 g1 g1' g2 g3 g5 g6
    exact paramField_local hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr
      h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2 hcP1 hcP2 hcA1
      hcA2 hc6 hγ0 hγC ha₅ h4 hLev hRow hrJ hcL1 hcL2 hcJ1 hcJ2 hσ hv hv' hskew hskew' hadm hadm' ht ht' hsplit hΦ
      hsc 𝔟 𝔟' h𝔟r (by linarith only [hA, ha₅]) (by linarith only [hf, ha₅]) (by linarith only [hA', ha₅])
      (by linarith only [hf', ha₅])
  · -- (v) the decay
    intro 𝔟 𝔟' h𝔟 h𝔟' hE hE' y
    obtain ⟨-, hbn, hA, -, -, -, -, -, -⟩ := PC 𝔟 h𝔟 hE
    obtain ⟨-, hbn', hA', -, -, -, -, -, -⟩ := PC 𝔟' h𝔟' hE'
    have hb1 : B' * nb 𝔟 ≤ a₅ := by have h := mul_nonneg hB'0.le (layerNorm_nonneg' Zs 𝔟); linarith only [hbn, h]
    have hb2 : B' * nb 𝔟' ≤ a₅ := by
      have h := mul_nonneg hB'0.le (layerNorm_nonneg' Zs 𝔟'); linarith only [hbn', h]
    have hw := pfWeight_rate (S := S) (by linarith only [hθ0] : (0 : ℝ) ≤ θ / 2) y
    have h1 := yNorm_le_response Φ.U β ((ℋ 𝔟).val - (ℋ 𝔟').val) hw.1 y
    rw [pfWeight_self, one_mul] at h1
    have h2 := paramFieldSrc_lipschitz hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf
      hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2 hcP1
      hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv hskew hadm ht ha₅ h4 hB'0.le hC70 hw h𝔟 h𝔟' hb1 hb2
      (by linarith only [hA, ha₅]) (by linarith only [hA', ha₅]) (𝔣 := f₀) (𝔣' := f₀) hf0' hf0'
    rw [sub_self, Submodule.coe_zero, CoreLean.RetainedVariational.background_triple_zero_norm _ _ hw.1, add_zero] at h2
    have h3 := layerNorm_le_sum (Z := Zs) (fun z => (hw.1 z).le) (𝔟 - 𝔟')
    have hfil : Finset.univ.filter (fun c : retainedTripleSetRows Zs => (𝔟 - 𝔟') c ≠ 0) =
        Finset.univ.filter (fun c => 𝔟 c ≠ 𝔟' c) :=
      Finset.filter_congr fun c _ => by rw [Pi.sub_apply, sub_ne_zero]
    rw [hfil] at h3
    set Sv := ∑ c ∈ Finset.univ.filter (fun c => 𝔟 c ≠ 𝔟' c),
      Real.exp (-(θ / 2 * dB S (layerInitialCenter c.val) y)) * c.val.ac * ‖𝔟 c - 𝔟' c‖ with hSv
    have h3' : retainedTripleSetLayerNorm Zs (pfWeight S (θ / 2) y) (𝔟 - 𝔟') ≤ Sv := h3
    have hSv0 : 0 ≤ Sv := Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (LBond.ac_pos _).le) (norm_nonneg _)
    have e : (paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ t) (Quad.move U v) 𝔟 f₀ - paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT
        (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ t) (Quad.move U v) 𝔟' f₀).val =
        (ℋ 𝔟).val - (ℋ 𝔟').val := rfl
    rw [e] at h2
    have hck0 : 0 ≤ CTr * k ^ 7 := by positivity
    have hck : 2 * (CTr * k ^ 7) ≤ C₁₉ := by linarith only [hCk, hck0]
    calc yNorm Φ.U β ((ℋ 𝔟).val - (ℋ 𝔟').val) y ≤ 2 * (C₇ * Sv) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3' hC70)) zero_le_two)
      _ ≤ 2 * (CTr * k ^ 7 * E * Sv) := by
          gcongr
      _ = 2 * (CTr * k ^ 7) * E * Sv := by ring
      _ ≤ C₁₉ * E * Sv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hck hE0'.le) hSv0
  · -- (vi) the covariance
    intro u hu h16 hadm'' 𝔟 h𝔟 hE16
    have hnb := layerNorm_nonneg' Zs 𝔟
    have hE : E * nb 𝔟 ≤ c₁₂ := by
      have : 0 ≤ E * nb 𝔟 := mul_nonneg hE0'.le hnb
      linarith only [hE16, this]
    obtain ⟨-, -, hA, hf, h5, h6, -, -, -⟩ := PC 𝔟 h𝔟 hE
    exact paramField_covariant hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV
      hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2 hcP1 hcP2
      hcA1 hcA2 hc6 hγ0 hγC ha₅ h4 hLev hRow hrJ hcL1 hcL2 hcJ1 hcJ2 hσ hv hskew hadm ht hu h16 hadm'' hρ hρr 𝔟
      (by linarith only [hA, ha₅]) hf h5 h6
  · -- (vii) an arbitrary source
    have hz : ℋs 0 0 = 0 := paramFieldSrc_zero hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10
      hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512
      hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv hskew hadm ht ha₅ h4
    -- the smallness of `𝔟` and of `𝔣`
    have hsplitE : ∀ (𝔟 : retainedTripleSetRows Zs → Mat) (V : Config N (SequenceAverages.N0 S)) (𝔣 : F1),
        E * (nb 𝔟 + landauFieldNorm V (fun _ => 1) 𝔣) ≤ c₁₂ →
        E * nb 𝔟 ≤ c₁₂ ∧ landauFieldNorm V (fun _ => 1) 𝔣 * B' ^ 7 ≤ D ∧ 0 ≤ landauFieldNorm V (fun _ => 1) 𝔣 :=
      fun 𝔟 V 𝔣 hE => by
        have h1 := layerNorm_nonneg' Zs 𝔟
        have h2 := landauFieldNorm_nonneg V (fun _ => 1) (fun _ => zero_le_one) 𝔣
        have h3 : 0 ≤ E * nb 𝔟 := mul_nonneg hE0'.le h1
        have h4' : 0 ≤ E * landauFieldNorm V (fun _ => 1) 𝔣 := mul_nonneg hE0'.le h2
        refine ⟨by linarith only [hE, h4'], hpow _ h2 (by linarith only [hE, h3]), h2⟩
    have hz0 : landauFieldNorm Φ.U (fun _ => 1) (0 : F1) < a₅ / 4 := by
      rw [landauFieldNorm_zero']; linarith only [ha₅]
    refine ⟨hz, fun 𝔟 𝔣 h𝔟 hE y M hM => ?_, fun W _ _ _ τ φ χ ψf hvw hskw 𝔟 𝔣 h𝔟 hE => ?_,
      fun C U' t' v' hv' hskew' hadm' ht' hsplit hΦ hsc 𝔟 𝔟' 𝔣 𝔣' h𝔟 h𝔟' hE hE' h𝔟r h𝔣r => ?_,
      fun u hu h16 hadm'' 𝔟 𝔣 𝔣' h𝔟 hE16 h𝔣 => ?_⟩
    · obtain ⟨hEb, hfD, hf0⟩ := hsplitE 𝔟 Φ.U 𝔣.val hE
      obtain ⟨-, hbn, hA, -, -, -, h7, -, -⟩ := PC 𝔟 h𝔟 hEb
      have hf64 := h7 _ hf0 hfD
      have hb1 : B' * nb 𝔟 ≤ a₅ := by have h := mul_nonneg hB'0.le (layerNorm_nonneg' Zs 𝔟); linarith only [hbn, h]
      have hw := pfWeight_rate (S := S) (by linarith only [hθ0] : (0 : ℝ) ≤ θ / 2) y
      have hM0 : 0 ≤ M := le_trans (mul_nonneg (Real.exp_pos _).le (yNorm_nonneg _ _ _ _)) (hM y)
      have h1 := yNorm_le_response Φ.U β (ℋs 𝔟 𝔣).val hw.1 y
      rw [pfWeight_self, one_mul] at h1
      have h2 := paramFieldSrc_lipschitz hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf
        hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2
        hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv hskew hadm ht ha₅ h4 hB'0.le hC70 hw h𝔟 hz0L hb1 hbn0
        (by linarith only [hA, ha₅]) hA0' (𝔣 := 𝔣) (𝔣' := 0) (by linarith only [hf64, ha₅]) hz0
      have e1 : (paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
          (extendParam σ t) (Quad.move U v) 𝔟 𝔣 - paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT
          (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ t) (Quad.move U v) 0 0).val =
          (ℋs 𝔟 𝔣).val := by
        show (ℋs 𝔟 𝔣 - ℋs 0 0).val = _
        rw [hz, sub_zero]
      rw [e1, sub_zero, sub_zero] at h2
      have h3 := layerNorm_le_sum (Z := Zs) (fun z => (hw.1 z).le) 𝔟
      set Sv := ∑ c ∈ Finset.univ.filter (fun c => 𝔟 c ≠ 0),
        Real.exp (-(θ / 2 * dB S (layerInitialCenter c.val) y)) * c.val.ac * ‖𝔟 c‖ with hSv
      have h3' : retainedTripleSetLayerNorm Zs (pfWeight S (θ / 2) y) 𝔟 ≤ Sv := h3
      have hSv0 : 0 ≤ Sv := Finset.sum_nonneg fun c _ =>
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (LBond.ac_pos _).le) (norm_nonneg _)
      have h4' := response_le_of_yNorm hRM4 Φ.U β 𝔣.val (by linarith only [hθ0] : (0 : ℝ) ≤ θ / 2) hw hM0
        (fun y' => hM y')
      set X := (S.L : ℝ) ^ 2 * Real.exp (θ / 2 * (4 * S.L + 2)) with hXdef
      have hck0 : 0 ≤ CTr * k ^ 7 := by positivity
      calc yNorm Φ.U β (ℋs 𝔟 𝔣).val y ≤ 2 * (C₇ * (Sv + (2 + X) * M)) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (add_le_add h3' h4') hC70))
              zero_le_two)
        _ ≤ 2 * (C₇ * ((2 + X) * (Sv + M))) := by
            gcongr
            nlinarith only [hSv0, hX0, hM0]
        _ ≤ 2 * (CTr * k ^ 7 * E * ((2 + X) * (Sv + M))) := by
            gcongr
        _ = 2 * (2 + X) * (CTr * k ^ 7) * E * (Sv + M) := by ring
        _ ≤ C₁₉ * E * (Sv + M) := by
            gcongr
    · obtain ⟨hEb, hfD, hf0⟩ := hsplitE 𝔟 Φ.U 𝔣.val hE
      obtain ⟨-, hbn, hA, -, -, -, h7, h9, hF10⟩ := PC 𝔟 h𝔟 hEb
      have hf64 := h7 _ hf0 hfD
      have hb1 : B' * nb 𝔟 ≤ a₅ := by have h := mul_nonneg hB'0.le (layerNorm_nonneg' Zs 𝔟); linarith only [hbn, h]
      have hE10 := (hF10 _ hf0 hfD).trans_le (min_le_left _ _)
      exact paramFieldSrc_analyticAt hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL
        hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT ha₅ h4 P hGeo hPm hR' hc512
        hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hvw hskw (hgood0 τ φ) (χ := χ) h𝔟 hb1 (𝔣 := 𝔣) (ψf := ψf)
        (by linarith only [hA, ha₅]) (by linarith only [hf64, ha₅]) (by linarith only [hE10, ha₅])
    · obtain ⟨hsA', hsf', -⟩ := pf_sizes hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL
        hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hR' hc2 hγ0 hv' hskew' hadm' ht' hBpos hBT
      obtain ⟨hEb, hfD, hf0⟩ := hsplitE 𝔟 Φ.U 𝔣.val hE
      obtain ⟨hEb', hfD', hf0'⟩ := hsplitE 𝔟' (Quad.move U' v').U 𝔣'.val hE'
      obtain ⟨-, -, hA, -, -, -, h7, -, -⟩ := PC 𝔟 h𝔟 hEb
      obtain ⟨-, -, hA', -, -, -, -, -, -⟩ := pf_consts hBT1 hBB hcTr ha5 hCTr hC7 hC71 hγ0 hγD
        (layerNorm_nonneg' Zs 𝔟') (hpow _ (layerNorm_nonneg' Zs 𝔟') hEb')
        (landauFieldNorm_nonneg _ _ (fun _ => zero_le_one) _) (hsA' 𝔟' h𝔟')
        (landauFieldNorm_nonneg _ _ (fun _ => zero_le_one) _) hsf' hΓ hL0 hD0 g1 g1' g2 g3 g5 g6
      have hf64 := h7 _ hf0 hfD
      have hf64' := h7 _ hf0' hfD'
      exact paramFieldSrc_local hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV
        hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2 hcP1 hcP2
        hcA1 hcA2 hc6 hγ0 hγC ha₅ h4 hLev hRow hrJ hcL1 hcL2 hcJ1 hcJ2 hσ hv hv' hskew hskew' hadm hadm' ht ht'
        hsplit hΦ hsc 𝔟 𝔟' h𝔟r 𝔣 𝔣' h𝔣r (by linarith only [hA, ha₅]) (by linarith only [hf64, ha₅])
        (by linarith only [hA', ha₅]) (by linarith only [hf64', ha₅])
    · have hnb := layerNorm_nonneg' Zs 𝔟
      have hnf := landauFieldNorm_nonneg Φ.U (fun _ => 1) (fun _ => zero_le_one) 𝔣.val
      have hE : E * (nb 𝔟 + landauFieldNorm Φ.U (fun _ => 1) 𝔣.val) ≤ c₁₂ := by
        have : 0 ≤ E * (nb 𝔟 + landauFieldNorm Φ.U (fun _ => 1) 𝔣.val) := mul_nonneg hE0'.le (add_nonneg hnb hnf)
        linarith only [hE16, this]
      obtain ⟨hEb, hfD, hf0⟩ := hsplitE 𝔟 Φ.U 𝔣.val hE
      obtain ⟨-, -, hA, -, -, -, h7, h9, hF10⟩ := PC 𝔟 h𝔟 hEb
      have hf64 := h7 _ hf0 hfD
      exact paramFieldSrc_covariant hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL
        hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2 hcP1
        hcP2 hcA1 hcA2 hc6 hγ0 hγC ha₅ h4 hLev hRow hrJ hcL1 hcL2 hcJ1 hcJ2 hσ hv hskew hadm ht hu h16 hadm'' hρ hρr 𝔟
        𝔣 𝔣' h𝔣 (by linarith only [hA, ha₅]) hf64 (by linarith only [hf64, h9]) (hF10 _ hf0 hfD)
  · -- (viii) two sources
    have hRMl : (S.L : ℝ) ≤ RM := by linarith only [hRM4, hL0]
    have hRM2 : 2 * (S.L : ℝ) ≤ RM := by linarith only [hRM4, hL0]
    have hmM : 2 ≤ S.mM := by omega
    have hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM := by
      have h : (2 * S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by push_cast at hRM2 ⊢; linarith only [hRM2]
      exact_mod_cast h
    have hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RM := by
      have h1 : ((S.L ^ S.mM : ℕ) : ℝ) ≤ RM := by
        have : S.L ^ S.mM ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ (by have := S.one_le_R; omega)
        exact_mod_cast this
      nlinarith only [h12, h1, sq_nonneg (S.L : ℝ)]
    have hθδ : θ / 2 = δ / 2 / 4 := by rw [hθe]; ring
    have hc1 := (c1_pos S (by norm_num : (0 : ℝ) < 1 / 4) (half_pos hδ)).le
    have hE16 : 0 < Real.exp (16 * κp) := Real.exp_pos _
    have hC190 : 0 ≤ C₁₉ := le_trans (by positivity) hC19d
    refine ⟨fun s' Ss γ' hγ'0 hS hblk y d hd0 hd => ?_, fun s' hKanti γ' hγ' hblk c => ?_,
      fun ν hν i x M hM0 hMb => ?_⟩
    · have h := pf_green_source_decay hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL
        hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hs hs0 hadm hRMl hS hblk hγ'0 y hd
      have hy := yNorm_le_blockNorm Φ.U β (opParam m n Yc ωT KT s Φ s') y
      have hsp : vectorBlockSpacing S y.1 = SequenceAverages.a0 S * aB S y := by
        simp only [aB, vectorBlockSpacing]
      rw [hsp] at hy
      have hexp : Real.exp (-(δ / 2 / 2 * d)) ≤ Real.exp (-(θ / 2 * d)) := by
        rw [Real.exp_le_exp, hθδ]; nlinarith only [hd0, hδ]
      have hK0 : 0 ≤ countND RW * B * (S.L : ℝ) ^ 3 * Real.exp (2 * S.L * (δ / 2)) *
          (S.toContSeq).c1 (1 / 4) (δ / 2) := by
        have : (0 : ℝ) ≤ countND RW := by unfold countND; positivity
        positivity
      calc yNorm Φ.U β (opParam m n Yc ωT KT s Φ s') y
          ≤ 2 * (Real.exp (16 * κp) * countND RW * B * (S.L : ℝ) ^ 3 * Real.exp (2 * S.L * (δ / 2)) *
            (S.toContSeq).c1 (1 / 4) (δ / 2) * γ' * Real.exp (-(δ / 2 / 2 * d))) :=
            hy.trans (mul_le_mul_of_nonneg_left h zero_le_two)
        _ = 2 * (countND RW * B * (S.L : ℝ) ^ 3 * Real.exp (2 * S.L * (δ / 2)) * (S.toContSeq).c1 (1 / 4) (δ / 2)) *
            (Real.exp (16 * κp) * γ' * Real.exp (-(δ / 2 / 2 * d))) := by ring
        _ ≤ C₁₉ * (Real.exp (16 * κp) * γ' * Real.exp (-(θ / 2 * d))) :=
            mul_le_mul hC19b (mul_le_mul_of_nonneg_left hexp (mul_nonneg hE16.le hγ'0))
              (mul_nonneg (mul_nonneg hE16.le hγ'0) (Real.exp_pos _).le) hC190
        _ = C₁₉ * Real.exp (16 * κp) * γ' * Real.exp (-(θ / 2 * d)) := by ring
    · have hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-(θ / 2 * dB S y c))) ≤ (S.toContSeq).c1 (1 / 4) (δ / 2) :=
        fun c => by
          have h := summation_quarter (half_pos hδ) hr c
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) h
          rw [hθδ]
          simp only [dB, S.dF_comm y.1 c.1]
      have h := pf_transpose_bound hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV
        hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hc512 hadm ht hBpos hBT hRM8
        (by linarith only [hθ0] : (0 : ℝ) ≤ θ / 2) (by linarith only [hθ0] : θ / 2 ≤ θ) hc1 hSum s' hKanti hγ' hblk c
      have hBTk : BT ≤ k * Real.exp (16 * κp) := hBB.trans hB'k
      have hBT0 : 0 ≤ BT := zero_le_one.trans hBT1
      have hQ0 : 0 ≤ (N : ℝ) * Real.sqrt N * (S.toContSeq).c1 (1 / 4) (δ / 2) *
          (36 + 8 * (S.L : ℝ) ^ 2 * Real.exp (6 * (θ / 2))) * γ' := by positivity
      calc c.val.ac ^ 3 * ‖tripleSetLift0T hG Zs op (landauDivergenceCurrent Φ.U s'.1 s'.2.1 s'.2.2) c‖
          ≤ (N : ℝ) * (BT * Real.sqrt N * (S.toContSeq).c1 (1 / 4) (δ / 2) *
            (32 * γ' + 8 * (S.L : ℝ) ^ 2 * Real.exp (6 * (θ / 2)) * γ' + 4 * γ')) := h
        _ = BT * ((N : ℝ) * Real.sqrt N * (S.toContSeq).c1 (1 / 4) (δ / 2) *
            (36 + 8 * (S.L : ℝ) ^ 2 * Real.exp (6 * (θ / 2))) * γ') := by ring
        _ ≤ (k * Real.exp (16 * κp)) * ((N : ℝ) * Real.sqrt N * (S.toContSeq).c1 (1 / 4) (δ / 2) *
            (36 + 8 * (S.L : ℝ) ^ 2 * Real.exp (6 * (θ / 2))) * γ') := mul_le_mul_of_nonneg_right hBTk hQ0
        _ = (N : ℝ) * (k * Real.sqrt N * (S.toContSeq).c1 (1 / 4) (δ / 2) *
            (36 + 8 * (S.L : ℝ) ^ 2 * Real.exp (6 * (θ / 2)))) * (Real.exp (16 * κp) * γ') := by ring
        _ ≤ C₁₉ * (Real.exp (16 * κp) * γ') := mul_le_mul_of_nonneg_right hC19c (mul_nonneg hE16.le hγ')
        _ = C₁₉ * Real.exp (16 * κp) * γ' := by ring
    · have h := pf_QT_bound hD hcQ hnn hRM2 hRMn hmM hcc hadm ν hν i x hM0 hMb
      exact h.trans (mul_le_mul_of_nonneg_right hC19d hM0)
  · -- (ix) the conclusions of `prop:triple-set`
    have hC19' : CTr * k ^ 7 ≤ C₁₉ := by
      have h2 : (0 : ℝ) ≤ (S.L : ℝ) ^ 2 * Real.exp (θ / 2 * (4 * S.L + 2)) := by positivity
      have h3 : 0 ≤ CTr * k ^ 7 := by positivity
      exact (le_mul_of_one_le_left h3 (by linarith only [h2])).trans hC19a
    obtain ⟨D, hXD, hFPD⟩ := pf_fixedPoints_at hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10
      hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR'
      hc512 hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv hskew hadm ht
    refine ⟨B', c₄, κ, κ', C₇, rfl, ha₅, h4, hC71, hB'0, ?_, ?_, fun 𝔟 h𝔟 => ?_, D, hXD, hFPD⟩
    · exact hB'k.trans (mul_le_mul_of_nonneg_right hC19k (Real.exp_pos _).le)
    · exact hEk.trans (mul_le_mul_of_nonneg_right hC19' (Real.exp_pos _).le)
    · exact (hsA 𝔟 h𝔟).trans (mul_le_mul_of_nonneg_right hBB (layerNorm_nonneg' Zs 𝔟))
  · -- (x) the balls of the canonical functions
    intro 𝔟 h𝔟 hE
    obtain ⟨-, -, hA, hf, -, -, -, -, -⟩ := PC 𝔟 h𝔟 hE
    exact ⟨hA.trans (by linarith only [ha₅]), hf.trans (by linarith only [ha₅])⟩
  · -- (xi) the field at the data `0`: (vii) with `𝔟 = 0` and the force `𝔣₀`, whose block norms are at most twice its
    -- response norm (`yNorm_le_response`), at most `3B_TΓγ` (`pf_sizes`)
    intro y
    have hz : ℋs 0 0 = 0 := paramFieldSrc_zero hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10
      hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512
      hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv hskew hadm ht ha₅ h4
    have hz0 : landauFieldNorm Φ.U (fun _ => 1) (0 : F1) < a₅ / 4 := by
      rw [landauFieldNorm_zero']; linarith only [ha₅]
    have hBT0 : 0 ≤ BT := zero_le_one.trans hBT1
    set M := 2 * (3 * BT * (Γ * γ)) with hMdef
    have hM0 : 0 ≤ M := by have := mul_nonneg hΓ hγ0; positivity
    have hw := pfWeight_rate (S := S) (by linarith only [hθ0] : (0 : ℝ) ≤ θ / 2) y
    -- the block norms of `𝔣₀`
    have hMy : ∀ y' : Bp S, pfWeight S (θ / 2) y y' * yNorm Φ.U β f₀.val y' ≤ M := by
      intro y'
      have hy1 := yNorm_le_response Φ.U β f₀.val (w := fun _ => (1 : ℝ)) (fun _ => one_pos) y'
      rw [one_mul] at hy1
      have hwle : pfWeight S (θ / 2) y y' ≤ 1 := by
        simp only [pfWeight]
        rw [Real.exp_le_one_iff, neg_nonpos]
        exact mul_nonneg (by linarith only [hθ0]) ENNReal.toReal_nonneg
      have hyn := yNorm_nonneg Φ.U β f₀.val y'
      have hr2 : yNorm Φ.U β f₀.val y' ≤ M := by
        rw [hMdef]
        have := mul_le_mul_of_nonneg_left hsr (zero_le_two : (0 : ℝ) ≤ 2)
        linarith only [hy1, this]
      calc pfWeight S (θ / 2) y y' * yNorm Φ.U β f₀.val y' ≤ 1 * yNorm Φ.U β f₀.val y' :=
            mul_le_mul_of_nonneg_right hwle hyn
        _ ≤ M := by rw [one_mul]; exact hr2
    have h1 := yNorm_le_response Φ.U β (ℋs 0 f₀).val hw.1 y
    rw [pfWeight_self, one_mul] at h1
    have h2 := paramFieldSrc_lipschitz hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf
      hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2
      hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv hskew hadm ht ha₅ h4 hB'0.le hC70 hw hz0L hz0L hbn0 hbn0
      (by linarith only [hA00, ha₅]) hA0' (𝔣 := f₀) (𝔣' := 0) (by linarith only [hf00, ha₅]) hz0
    have e1 : (paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ t) (Quad.move U v) 0 f₀ - paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT
        (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ t) (Quad.move U v) 0 0).val =
        (ℋs 0 f₀).val := by
      show (ℋs 0 f₀ - ℋs 0 0).val = _
      rw [hz, sub_zero]
    rw [e1, sub_zero, sub_zero] at h2
    have h3 := layerNorm_le_sum (Z := Zs) (fun z => (hw.1 z).le) (0 : retainedTripleSetRows Zs → Mat)
    replace h3 : retainedTripleSetLayerNorm Zs (pfWeight S (θ / 2) y) (0 : retainedTripleSetRows Zs → Mat) ≤ 0 :=
      h3.trans (le_of_eq (by simp))
    have h4' := response_le_of_yNorm hRM4 Φ.U β f₀.val (by linarith only [hθ0] : (0 : ℝ) ≤ θ / 2) hw hM0 hMy
    set X := (S.L : ℝ) ^ 2 * Real.exp (θ / 2 * (4 * S.L + 2)) with hXdef
    have hck0 : 0 ≤ CTr * k ^ 7 := by positivity
    have hfield : (ℋ 0).val = (ℋs 0 f₀).val := rfl
    have hBTC : BT ≤ C₁₉ * Real.exp (16 * κp) :=
      hBB.trans (hB'k.trans (mul_le_mul_of_nonneg_right hC19k (Real.exp_pos _).le))
    have hMC : M ≤ 6 * C₁₉ * Real.exp (16 * κp) * (Γ * γ) := by
      rw [hMdef]
      have := mul_nonneg hΓ hγ0
      nlinarith only [hBTC, this]
    have hC190 : 0 ≤ C₁₉ := hck0.trans ((le_mul_of_one_le_left hck0 (by linarith only [hX0])).trans hC19a)
    rw [hfield]
    calc yNorm Φ.U β (ℋs 0 f₀).val y ≤ 2 * (C₇ * (0 + (2 + X) * M)) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (add_le_add h3 h4') hC70))
            zero_le_two)
      _ ≤ 2 * (CTr * k ^ 7 * E * ((2 + X) * (0 + M))) := by
          gcongr
          · nlinarith only [hX0, hM0]
      _ = 2 * (2 + X) * (CTr * k ^ 7) * E * M := by ring
      _ ≤ C₁₉ * E * M := by gcongr
      _ ≤ C₁₉ * E * (6 * C₁₉ * Real.exp (16 * κp) * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC190 (Real.exp_pos _).le)
          rw [← hΓdef]; linarith only [hMC]

end WalkFamilies
end CoreLean
