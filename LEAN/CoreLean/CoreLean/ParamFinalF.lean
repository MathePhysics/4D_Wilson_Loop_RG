module

public import CoreLean.ParamFinalE
public import CoreLean.ParamFieldM
public import CoreLean.ParamFieldL

@[expose] public section

/-!
# `prop:parameter-field`(viii): the transpose of `H₀(s)` at the quadruple

`pf_transpose_bound`: the bound of `tripleSetLift0T_bound` at a quadruple admissible on `Y(σ)`, with (T1) of the triple
(`pf_ops_good0`, at a smaller rate `θ'`), the transports along the bonds with an end in `Z(σ)` (`pf_bond_Ad_le`), and the
pointwise bounds of the forms of the source from its block norms (`divKind_pointwise`).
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
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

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


/-- **`prop:parameter-field`(viii), the transpose of `H₀(s)`, at the quadruple**: for a source in divergence form
`𝔰' = (K', ψ', p')` with `K'` antisymmetric and block norms `a_{j(y')}³[𝔰']_{y'} ≤ γ'`,
`a_c³‖(H₀(s)ᵀf_{𝔰'})(c)‖ ≤ N B_s√N C_sum(36 + 8L²e^{6θ'})γ'` at every row `c` of `Z(σ)`, for a rate `θ' ≤ θ` with
`Σ_y e^{-θ'd(y, c)} ≤ C_sum`. -/
theorem pf_transpose_bound {σ : Finset Torus} {U : Config N (SequenceAverages.N0 S)} {t : σ → ℂ} {v : Q4}
    (hc512 : ccube ≤ 1 / 512)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v)) (ht : ∀ c, ‖t c‖ < Real.exp κp) (hBpos : 0 < B) {BT : ℝ}
    (hBT : (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) (δ / 2) * (Real.exp (16 * κp) * countND RW * B) *
        (Real.exp (16 * S.L * ccube) + 2)) ≤ BT)
    (hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ RM) {θ' Csum : ℝ} (hθ'0 : 0 ≤ θ') (hθ' : θ' ≤ θ) (hCsum : 0 ≤ Csum)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-(θ' * dB S y c))) ≤ Csum)
    (s' : Src) (hKanti : ∀ i j x, s'.1 i j x = -s'.1 j i x) {γ' : ℝ} (hγ' : 0 ≤ γ')
    (hblk : ∀ y' : Bp S, (SequenceAverages.a0 S * aB S y') ^ 3 *
      (divKind (N := N) (S := S) β).blk (Quad.move U v).U s' y' ≤ γ') :
    let Zs := ZSigma hD m n Yc σ
    let op := paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)
    ∀ c : retainedTripleSetRows Zs,
      c.val.ac ^ 3 * ‖tripleSetLift0T hG Zs op (landauDivergenceCurrent (Quad.move U v).U s'.1 s'.2.1 s'.2.2) c‖ ≤
        (N : ℝ) * (BT * Real.sqrt N * Csum * (32 * γ' + 8 * (S.L : ℝ) ^ 2 * Real.exp (6 * θ') * γ' + 4 * γ')) := by
  intro Zs op c
  obtain ⟨-, -, -, hOps⟩ := pf_ops_good0 hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0
    hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm ht hBpos hBT
  have hBT0 : 0 ≤ BT := by
    have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    have hc1 := (c1_pos S (by norm_num : (0 : ℝ) < 1 / 4) (half_pos hδ)).le
    have hN : (0 : ℝ) ≤ countND RW := by unfold countND; positivity
    have hL3 : (0 : ℝ) ≤ (S.L : ℝ) ^ (3 : ℝ) := Real.rpow_nonneg hL0.le _
    exact le_trans (by positivity) hBT
  have hpt := fun x => divKind_pointwise (N := N) β (Quad.move U v).U s' x
  refine tripleSetLift0T_bound hG Zs (Quad.move U v).U op (opBounds_rate_mono hOps hθ') hBT0 hθ'0 hRM8 hCsum
    hSum (fun i z hz X => pf_bond_Ad_le hD hc512 hadm hz X) s'.1 s'.2.1 s'.2.2 hKanti hγ'
    (fun i j x => ((hpt x).1 i j).trans (hblk _)) (fun x => (hpt x).2.1.trans (hblk _))
    (fun i x => ((hpt x).2.2 i).trans (hblk _)) c

end WalkFamilies
end CoreLean
