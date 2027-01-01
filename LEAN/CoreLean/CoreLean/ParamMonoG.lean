module

public import CoreLean.ParamFinalD
public import CoreLean.ParamLocalisationE

@[expose] public section

/-!
# `prop:parameter-field`(iv), (vii): the function with a source does not depend on the set of cubes

The function `ℋ(s; 𝔟)` of `prop:parameter-field` in which the source is replaced by a form `𝔧`
(`eq:cut-source`), at parameters supported in `σ ⊆ σ₀`, is the function formed with `σ`; this is
`paramField_mono` for an arbitrary source.  If the cubes of `σ` are separated from the others, the
restriction of the function to them is the function formed with `σ`, for all parameters.
* `pf_small_le`, `PFSplitSrc`, `paramFieldSrc_mono`, `pf_splitSrc`. -/

open scoped Classical Matrix.Norms.L2Operator


noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology ParamExp

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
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
  (hHread : ∀ j Φ (f f' : LBond S → Matrix (Fin N) (Fin N) ℂ),
    (∀ c : LBond S, cm c ∈ enl (ωH j).last.1 0 → f c = f' c) → KH j Φ f = KH j Φ f')
  (h0read : ∀ j Φ (f f' : LBond S → Matrix (Fin N) (Fin N) ℂ),
    (∀ c : LBond S, cm c ∈ enl (ω0 j).last.1 0 → f c = f' c) → K0 j Φ f = K0 j Φ f')

/-- **A number `x ≥ 0` with `x e^{112κ₁} ≤ c₁₂` is at most `a₅/64`** (`pf_consts` at the data `0`). -/
theorem pf_small_le {Lr β κp k c₁₂ B' C₇ CTr BT cTr a₅ rJ x : ℝ} (hL0 : 0 < Lr) (hBT1 : 1 ≤ BT)
    (hBB : BT ≤ B') (hB'k : B' ≤ k * Real.exp (16 * κp)) (hcTr : 0 < cTr) (ha5 : cTr / B' ^ 3 ≤ a₅) (hCTr : 0 < CTr)
    (hC7 : C₇ ≤ CTr * B' ^ 7) (hC71 : 1 ≤ C₇) (hc₁₂ : 0 ≤ c₁₂)
    (g1 : 5 * Lr ^ 4 * Lr ^ (2 * β) * CTr * (k ^ 7 * c₁₂) ≤ 1)
    (g1' : 5 * Lr ^ 4 * Lr ^ (2 * β) * (k ^ 7 * c₁₂) ≤ 1)
    (g2 : 192 * (5 * Lr ^ 4 * Lr ^ (2 * β) + 1) * (k ^ 7 * c₁₂) ≤ cTr)
    (g3 : 64 * CTr * (k ^ 7 * c₁₂) ^ 2 ≤ cTr)
    (g5 : 64 * Lr * (6 * (5 * Lr ^ 4 * Lr ^ (2 * β)) * (k ^ 7 * c₁₂) + 2 * (k ^ 7 * c₁₂) +
      CTr * (k ^ 7 * c₁₂) ^ 2) < rJ)
    (g6 : 64 * Lr * (4 * (k ^ 7 * c₁₂) + CTr * (k ^ 7 * c₁₂) ^ 2) < rJ)
    (hx : 0 ≤ x) (hxE : x * Real.exp (112 * κp) ≤ c₁₂) : x ≤ a₅ / 64 := by
  have hB'0 : 0 < B' := lt_of_lt_of_le one_pos (hBT1.trans hBB)
  have hk0 : 0 ≤ k := by
    by_contra hk
    have : k * Real.exp (16 * κp) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hk) (Real.exp_pos _)
    linarith only [this, hB'k, hB'0]
  have hE7 : Real.exp (112 * κp) = Real.exp (16 * κp) ^ 7 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hxD : x * B' ^ 7 ≤ k ^ 7 * c₁₂ := by
    have h1 : B' ^ 7 ≤ (k * Real.exp (16 * κp)) ^ 7 := pow_le_pow_left₀ hB'0.le hB'k 7
    calc x * B' ^ 7 ≤ x * (k * Real.exp (16 * κp)) ^ 7 := mul_le_mul_of_nonneg_left h1 hx
      _ = k ^ 7 * (x * Real.exp (112 * κp)) := by rw [hE7]; ring
      _ ≤ k ^ 7 * c₁₂ := mul_le_mul_of_nonneg_left hxE (pow_nonneg hk0 7)
  have hD0 : 0 ≤ k ^ 7 * c₁₂ := mul_nonneg (pow_nonneg hk0 7) hc₁₂
  have hΓ : 0 ≤ 5 * Lr ^ 4 * Lr ^ (2 * β) := by positivity
  exact (pf_consts (nb := 0) (nA := 0) (nf := 0) (γ := 0) (L := Lr) hBT1 hBB hcTr ha5 hCTr hC7 hC71 le_rfl
    (by rw [zero_mul]; exact hD0) le_rfl (by rw [zero_mul]; exact hD0) le_rfl (le_of_eq (mul_zero _).symm) le_rfl
    (by simp) hΓ hL0 hD0 g1 g1' g2 g3 g5 g6).2.2.2.2.2.2.1 x hx hxD

/-- **The function with a source on a set of cubes which is separated from the others, or on the others of which the
parameters vanish, is that of these cubes** (`prop:parameter-field`(iv), (vii)).  Let `σ ⊆ σ₀`.  Either the cubes of
`Y_c` and of `σ` split `Y(σ₀)`, and `X` is their union, or the parameters vanish on the cubes of `σ₀` which are not in
`σ`, and `X` is the torus.  The restrictions to `X` of the force `G̃(s)𝔧` and of the function formed with this force, for
the parameters `q` on `σ₀`, are the force and the function which are formed with `σ` and with `q` on `σ`; for the
functions the data and the two forces are to be small. -/
def PFSplitSrc {G : GaugeGroup N} (hG : G.LieInput) (m n : ℕ) (Yc : Set Torus) (κp β ccube cE γ : ℝ)
    (RX : ℕ) {IH I0 IT : Type} (ωH : IH → RWalk hD RW) (KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ω0 : I0 → RWalk hD RW) (K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ωT : IT → RWalk hD RW) (KT : IT → Quad S N → Src →L[ℂ] F1) (c₁₂ a₃ a₅ : ℝ) : Prop :=
  ∀ (σ₀ : Finset Torus), (σ₀ : Set Torus) ⊆ paramCubes (S := S) m n Yc →
  ∀ (U : Config N (SequenceAverages.N0 S)) (v : Q4), LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
    Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ₀)
      (Quad.move U v) →
  ∀ (σ : Finset σ₀) (q : σ₀ → ℂ), (∀ i, ‖q i‖ < Real.exp κp) →
  ∀ X : Set Torus, (X = Yc ∪ ⋃ c ∈ (finT σ : Set Torus), cell (piSide (S := S) m n) c ∧
      (∀ c ∈ paramCubes (S := S) m n Yc, Disjoint (cell (piSide (S := S) m n) c) Yc) ∧
      SplitBy (hD := hD) (RW := RW) (YSigma (S := S) m n Yc σ₀) (YSigma (S := S) m n Yc (finT σ))) ∨
      (X = Set.univ ∧ ∀ i ∉ σ, q i = 0) →
  ∀ (𝔟 : LBond S → Mat) (𝔧 : F1),
    let Φ := Quad.move U v
    let f := (paramTripleOps hG (ZSigma hD m n Yc σ₀) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ₀ q) Φ).green
      (retainedTripleCompress hG _ 𝔧)
    let q' : finT σ → ℂ := fun c => q ⟨c.val, finT_sub σ c.prop⟩
    let f' := (paramTripleOps hG (ZSigma hD m n Yc (finT σ)) m n Yc ωH KH ω0 K0 ωT KT
      (extendParam (finT σ) q') Φ).green (retainedTripleCompress hG _ 𝔧)
    formP X f.val = f'.val ∧
    ((∀ c : LBond S, c.1.2.1 ∈ ZSigma hD m n Yc σ₀ → 𝔟 c ∈ G.lieC) →
    Real.exp (112 * κp) * (retainedTripleSetLayerNorm (ZSigma hD m n Yc σ₀) (fun _ => 1)
      (rowsOf (ZSigma hD m n Yc σ₀) 𝔟) + landauFieldNorm Φ.U (fun _ => 1) f.val) ≤ c₁₂ →
    Real.exp (112 * κp) * landauFieldNorm Φ.U (fun _ => 1) f'.val ≤ c₁₂ →
    formP X (paramFieldSrc hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ q) Φ
        (rowsOf (ZSigma hD m n Yc σ₀) 𝔟) f).val =
      (paramFieldSrc hG m n Yc (finT σ) ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam (finT σ) q') Φ
        (rowsOf (ZSigma hD m n Yc (finT σ)) 𝔟) f').val)

include hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r
  hTf hTL hTV hTr hTl hTfac hHread h0read

/-- **The function with the source `𝔧` does not depend on the set with which it is formed**
(`prop:parameter-field`(iv), (vii)): `paramField_mono` for the force `G̃(s)𝔧` of any source `𝔧`, with
the equality of the two forces. -/
theorem paramFieldSrc_mono (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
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
    (hγ0 : 0 ≤ γ) (hγC : 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ ≤ min 1 (1 / C₇))
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B')
    {σ σ' : Finset Torus} (hσσ : σ' ⊆ σ) (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
    {U : Config N (SequenceAverages.N0 S)} {t : σ → ℂ} {v : Q4} (hv : LieCQuad G v)
    (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v)) (ht : ∀ c, ‖t c‖ < Real.exp κp) (ht0 : ∀ c : σ, c.val ∉ σ' → t c = 0)
    (𝔟 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) (𝔧 : F1) :
    let Φ := Quad.move U v
    let hZ : ZSigma hD m n Yc σ' ⊆ ZSigma hD m n Yc σ := ZSigma_mono (Finset.coe_subset.2 hσσ)
    let op := paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) Φ
    let op' := paramTripleOps hG (ZSigma hD m n Yc σ') m n Yc ωH KH ω0 K0 ωT KT
      (extendParam σ' (fun c => t ⟨c.val, hσσ c.prop⟩)) Φ
    let f₀ := op.green (retainedTripleCompress hG (ZSigma hD m n Yc σ) 𝔧)
    let f₀' := op'.green (retainedTripleCompress hG (ZSigma hD m n Yc σ') 𝔧)
    f₀.val = f₀'.val ∧
    (landauFieldNorm Φ.U (fun _ => 1) (op.H₀ 𝔟).val ≤ a₅ → landauFieldNorm Φ.U (fun _ => 1) f₀.val ≤ a₅ / 4 →
    (paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ t)
        Φ 𝔟 f₀).val =
      (paramFieldSrc hG m n Yc σ' ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ' (fun c => t ⟨c.val, hσσ c.prop⟩)) Φ (rowRes hZ 𝔟) f₀').val) := by
  intro Φ hZ op op' f₀ f₀'
  set t' : σ' → ℂ := fun c => t ⟨c.val, hσσ c.prop⟩
  have hσ' : (σ' : Set Torus) ⊆ paramCubes (S := S) m n Yc := (Finset.coe_subset.2 hσσ).trans hσ
  have ht' : ∀ c, ‖t' c‖ < Real.exp κp := fun c => ht _
  have hadm' := hadm.mono (YSigma_mono (S := S) (m := m) (n := n) (Yc := Yc) (Finset.coe_subset.2 hσσ))
  obtain ⟨D, -, hFPD⟩ := pf_fixedPoints_at hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10
    hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR'
    hc512 hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv hskew hadm ht
  obtain ⟨D', -, hFPD'⟩ := pf_fixedPoints_at hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10
    hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR'
    hc512 hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ' hv hskew hadm' ht'
  obtain ⟨hH, hH₀, hgr⟩ := mono_ops hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL
    hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hHread h0read hσσ hadm ht ht0 hBpos hBT
  have hff : f₀.val = f₀'.val := by
    change (op.green _).val = (op'.green _).val
    rw [hgr, compress_compress_sub hZ]
  exact ⟨hff, fun hB hf => solCan_mono hZ hH hH₀ hgr hFPD hFPD' rfl rfl ha₅ h4 𝔟 hff hB hf⟩

/-- **`PFSplitSrc` at the constants of `pf_conclusions`.** -/
theorem pf_splitSrc (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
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
    (hγ0 : 0 ≤ γ)
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B')
    {cL cJ rJ : ℝ} (hLev : PFLevelConsts G S.L cL) (hRow : PFRowConsts G S.L cJ rJ) (hrJ : 0 < rJ)
    (hcL1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cL) (hcL2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cL)
    (hcJ1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cJ) (hcJ2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cJ)
    {k cTr CTr c₁₂ C₁₉ θ' : ℝ} (hBT1 : 1 ≤ BT) (hBB : BT ≤ B') (hB'k : B' ≤ k * Real.exp (16 * κp))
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
    (hPF : PFConclusions hG m n Yc κp β B δ θ' ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius S.L c₄ κ κ' B') a₅) :
    PFSplitSrc hG m n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ := by
  classical
  intro σ₀ hσ₀ U v hv hskew hadm σ q hq X hX 𝔟 𝔧 Φ f q' f'
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hγC := pf_gammaC (Lr := S.L) hL0 hγ0 hBT1 hBB hB'k hcTr ha5 hCTr hC7 hC71 hc₁₂
    g1 g1' g2 g3 g5 g6 hγE
  rcases hX with ⟨hXC, hYc, hsplit⟩ | ⟨hXu, hzero⟩
  swap
  · -- the parameters vanish on the other cubes
    have key : f.val = f'.val ∧
        (landauFieldNorm Φ.U (fun _ => 1) ((paramTripleOps hG (ZSigma hD m n Yc σ₀) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ₀ q) Φ).H₀
            (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val ≤ a₅ → landauFieldNorm Φ.U (fun _ => 1) f.val ≤ a₅ / 4 →
        (paramFieldSrc hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ₀ q) Φ
            (rowsOf (ZSigma hD m n Yc σ₀) 𝔟) f).val =
          (paramFieldSrc hG m n Yc (finT σ) ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
            (extendParam (finT σ) q') Φ (rowsOf (ZSigma hD m n Yc (finT σ)) 𝔟) f').val) :=
      paramFieldSrc_mono hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV
        hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hHread h0read hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512
        hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC ha₅ h4 (finT_sub σ) hσ₀ hv hskew hadm hq
        (fun c hc => hzero c (fun h => hc ((mem_finT σ c).2 h))) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟) 𝔧
    have hformX (A : F1) : formP X A = A := by
      rw [hXu]
      exact funext fun μ => funext fun x => ite_eq_left (Set.mem_univ _)
    refine ⟨by rw [hformX, key.1], fun h𝔟 hE _ => ?_⟩
    have hE0 : 0 ≤ Real.exp (112 * κp) := (Real.exp_pos (112 * κp)).le
    have hnf : 0 ≤ landauFieldNorm Φ.U (fun _ => 1) f.val := landauFieldNorm_nonneg Φ.U (fun _ => 1) (fun _ => zero_le_one) f.val
    have hx : 0 ≤ Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ₀) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟) :=
      mul_nonneg hE0 (layerNorm_nonneg' (ZSigma hD m n Yc σ₀) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟))
    have hy : 0 ≤ Real.exp (112 * κp) * landauFieldNorm Φ.U (fun _ => 1) f.val := mul_nonneg hE0 hnf
    rw [mul_add] at hE
    obtain ⟨-, -, -, -, -, -, -, -, -, hball, -⟩ := hPF σ₀ hσ₀ U q v hv hskew hadm hq
    have hf : landauFieldNorm Φ.U (fun _ => 1) f.val ≤ a₅ / 64 :=
      pf_small_le (Lr := S.L) hL0 hBT1 hBB hB'k hcTr ha5 hCTr hC7 hC71 hc₁₂ g1 g1' g2 g3 g5 g6 hnf
        (by rw [mul_comm]; linarith only [hE, hx])
    have hnb : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ₀) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟) ≤ c₁₂ := by
      linarith only [hE, hy]
    have hB : landauFieldNorm Φ.U (fun _ => 1) ((paramTripleOps hG (ZSigma hD m n Yc σ₀) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ₀ q) Φ).H₀
        (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val ≤ a₅ :=
      (hball (rowsOf (ZSigma hD m n Yc σ₀) 𝔟) (fun c => h𝔟 c.val c.prop) hnb).1
    exact (hformX _).trans (key.2 hB (by linarith only [hf, ha₅]))
  subst hXC
  set C : Set Torus := Yc ∪ ⋃ c ∈ (finT σ : Set Torus), cell (piSide (S := S) m n) c
  -- the parameters `q₁` which are `q` on `σ` and zero on the other cubes
  set q₁ : σ₀ → ℂ := fun c => if c ∈ σ then q c else 0 with hq₁
  have hq₁n : ∀ c, ‖q₁ c‖ < Real.exp κp := fun c => by
    simp only [hq₁]
    split_ifs
    · exact hq c
    · rw [norm_zero]; exact Real.exp_pos _
  have hq₁' : (fun c : finT σ => q₁ ⟨c.val, finT_sub σ c.prop⟩) = q' := funext fun c =>
    ite_eq_left ((mem_finT σ _).1 c.prop)
  have hsC : ∀ c ∈ paramCubes (S := S) m n Yc,
      (∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ C ∧ S.ef x ∈ cell (piSide (S := S) m n) c) →
      extendParam σ₀ q c = extendParam σ₀ q₁ c := by
    rintro c hc ⟨x, hxC, hxc⟩
    rcases hxC with hxY | hxσ
    · exact absurd hxY (Set.disjoint_left.1 (hYc c hc) hxc)
    · obtain ⟨d, hd, hxd⟩ := Set.mem_iUnion₂.1 hxσ
      have hdσ := finT_sub σ hd
      obtain rfl := cell_unique hmn hc.1 (hσ₀ hdσ).1 hxc hxd
      unfold extendParam
      rw [dite_eq_left hdσ, dite_eq_left hdσ]
      exact (ite_eq_left ((mem_finT σ ⟨c, hdσ⟩).1 hd)).symm
  have hsplit' : SplitBy (hD := hD) (RW := RW) (YSigma (S := S) m n Yc σ₀) (S.ef ⁻¹' C) := hsplit
  have hΦ : (Quad.move U v).EqOn (Quad.move U v) (S.ef ⁻¹' C) :=
    ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
  have key := paramFieldSrc_mono hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV
    hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hHread h0read hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512
    hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC ha₅ h4 (finT_sub σ) hσ₀ hv hskew hadm hq₁n
    (fun c hc => ite_eq_right (fun h => hc ((mem_finT σ c).2 h))) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟) 𝔧
  rw [hq₁'] at key
  set f₁ := (paramTripleOps hG (ZSigma hD m n Yc σ₀) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ₀ q₁) Φ).green
    (retainedTripleCompress hG _ 𝔧) with hf₁
  have hf₁' : f₁.val = f'.val := key.1
  -- a form of the space of `σ` vanishes off `C`
  have hformC : ∀ A : retainedTripleFineSpace hG (ZSigma hD m n Yc (finT σ)), formP C A.val = A.val := fun A => by
    funext μ x
    by_cases hx : S.ef x ∈ C
    · exact ite_eq_left hx
    · refine (ite_eq_right hx).trans ?_
      by_contra h
      obtain ⟨c, -, hcY, y, hy, hyx⟩ := space_ne_zero_mem A (Ne.symm h)
      exact hx (hyx ▸ hcY (enl_mono c (by norm_num) hy))
  have hfC : formP C f.val = formP C f₁.val := by
    have hb := (pf_blocks hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV
    hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm hq hBpos hBT hsplit').2.2 (retainedTripleCompress hG _ 𝔧)
    have hb₁ := (pf_blocks hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV
    hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm hq₁n hBpos hBT hsplit').2.2 (retainedTripleCompress hG _ 𝔧)
    have hbC := (pf_blocksC hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV
    hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm hadm hq hq₁n hBpos hBT hsplit' hΦ hsC).2.2 (retainedTripleCompress hG _ 𝔧)
    exact hb.trans (hbC.symm.trans hb₁.symm)
  refine ⟨by rw [hfC, hf₁', hformC], fun h𝔟 hE hE' => ?_⟩
  have hnb := layerNorm_nonneg' (ZSigma hD m n Yc σ₀) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)
  have hnf := landauFieldNorm_nonneg Φ.U (fun _ => 1) (fun _ => zero_le_one) f.val
  have hnf' := landauFieldNorm_nonneg Φ.U (fun _ => 1) (fun _ => zero_le_one) f'.val
  have hE0 := (Real.exp_pos (112 * κp)).le
  rw [mul_add] at hE
  have hx := mul_nonneg hE0 hnb
  have hy := mul_nonneg hE0 hnf
  have h𝔟Z : ∀ c : retainedTripleSetRows (ZSigma hD m n Yc σ₀), rowsOf (ZSigma hD m n Yc σ₀) 𝔟 c ∈ G.lieC :=
    fun c => h𝔟 c.val c.prop
  obtain ⟨-, -, -, -, -, -, -, -, -, hball, -⟩ := hPF σ₀ hσ₀ U q v hv hskew hadm hq
  obtain ⟨-, -, -, -, -, -, -, -, -, hball₁, -⟩ := hPF σ₀ hσ₀ U q₁ v hv hskew hadm hq₁n
  have hB := (hball _ h𝔟Z (by linarith only [hE, hy])).1
  have hB₁ := (hball₁ _ h𝔟Z (by linarith only [hE, hy])).1
  have hf : landauFieldNorm Φ.U (fun _ => 1) f.val ≤ a₅ / 64 :=
    pf_small_le (Lr := S.L) hL0 hBT1 hBB hB'k hcTr ha5 hCTr hC7 hC71 hc₁₂ g1 g1' g2 g3 g5 g6 hnf
      (by rw [mul_comm]; linarith only [hE, hx])
  have hf₁b : landauFieldNorm Φ.U (fun _ => 1) f₁.val ≤ a₅ / 64 := by
    rw [hf₁']
    exact pf_small_le (Lr := S.L) hL0 hBT1 hBB hB'k hcTr ha5 hCTr hC7 hC71 hc₁₂ g1 g1' g2 g3 g5 g6 hnf'
      (by rw [mul_comm]; exact hE')
  have hl := paramFieldSrc_local hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV
    hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2 hcP1 hcP2
    hcA1 hcA2 hc6 hγ0 hγC ha₅ h4 hLev hRow hrJ hcL1 hcL2 hcJ1 hcJ2 hσ₀ hv hv hskew hskew hadm hadm hq hq₁n
    hsplit' hΦ hsC (rowsOf (ZSigma hD m n Yc σ₀) 𝔟) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟) rfl f f₁ hfC hB
    (by linarith only [hf, ha₅]) hB₁ (by linarith only [hf₁b, ha₅])
  refine hl.symm.trans ((congrArg (formP C) (key.2 hB₁ (by linarith only [hf₁b, ha₅]))).trans ?_)
  exact hformC _

end WalkFamilies
end CoreLean
