module

public import CoreLean.ParamFieldH
public import CoreLean.ParamFieldX
public import CoreLean.ParamFinalA

@[expose] public section

/-!
# `prop:parameter-field`: the sizes of the data of the triple

`pf_sizes`: at a quadruple admissible on `Y(σ)`, `‖H₀(s)𝔟‖_{∞,*} ≤ B_s‖𝔟‖_{∞,(-1)}` and `‖𝔣₀‖_{∞,*} ≤ 3B_sγ''`, the two
bounds from which the choice of `c₁₂` in the proof of the core derives the conditions of the triple.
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

/-- **The sizes of the data of the triple at a quadruple**: `‖H₀(s)𝔟‖_{∞,*} ≤ B_s‖𝔟‖_{∞,(-1)}` for data with values in
`𝔤^c`, and `‖𝔣₀‖_{∞,*} ≤ 3B_sγ''` for `𝔣₀ = G̃(s)π_Z𝐉`, `γ'' = 5L⁴L^{2β}γ`, by (T1), (T3) with the weight `1`
(`pf_ops_good0`, `force_bound`) and the bounds (b) of the second entry on the enlargement (`triple_data`); the bound of
`𝔣₀` holds in the response norm. -/
theorem pf_sizes {σ : Finset Torus} {U : Config N (SequenceAverages.N0 S)} {t : σ → ℂ} {v : Q4}
    (hR' : 12 * S.L ≤ S.R) (hc2 : 32 * (S.L : ℝ) ^ 2 * ccube ≤ 1) (hγ0 : 0 ≤ γ)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v)) (ht : ∀ c, ‖t c‖ < Real.exp κp) (hBpos : 0 < B) {BT : ℝ}
    (hBT : (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) (δ / 2) * (Real.exp (16 * κp) * countND RW * B) *
        (Real.exp (16 * S.L * ccube) + 2)) ≤ BT) :
    let Zs := ZSigma hD m n Yc σ
    let Φ := Quad.move U v
    let op := paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) Φ
    (∀ 𝔟 : retainedTripleSetRows Zs → Mat, (∀ c, 𝔟 c ∈ G.lieC) →
      landauFieldNorm Φ.U (fun _ => 1) (op.H₀ 𝔟).val ≤ BT * retainedTripleSetLayerNorm Zs (fun _ => 1) 𝔟) ∧
    (landauFieldNorm Φ.U (fun _ => 1)
      (op.green (retainedTripleCompress hG Zs (retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p)))).val ≤
        3 * BT * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ) ∧
      retainedTripleResponseNorm Φ.U (fun _ => 1) β
        (op.green (retainedTripleCompress hG Zs (retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p)))).val ≤
        3 * BT * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ)) := by
  intro Zs Φ op
  obtain ⟨-, -, -, hOps⟩ := pf_ops_good0 hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0
    hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm ht hBpos hBT
  have hw1 : landauWeightOfRate θ (fun _ : Bp S => (1 : ℝ)) := WalkLocal.one_weightOfRate S hθ0
  have hw0 : ∀ y : Bp S, (0 : ℝ) < (fun _ : Bp S => (1 : ℝ)) y := fun _ => one_pos
  refine ⟨fun 𝔟 h𝔟 => ?_, ?_⟩
  · exact (retainedTripleResponseNorm_field_le _ _ hw0 β _).trans ((hOps.lift _ hw1 𝔟 h𝔟).2)
  · obtain ⟨hK, hψ, hp, h1, h2, h3⟩ := triple_data hD hR' h12 h10 hc0 hc2 hβ hγ0 hadm
      (fun i j x _ => ⟨hv.2.1 i j x, hskew i j x⟩) (fun x _ => hv.2.2.1 x) (fun i x _ => hv.2.2.2 i x)
    have hF := force_bound hG hOps hw1 hK hψ hp
    have hB0 : 0 ≤ BT := le_trans (by
      have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
      have hc1 := (c1_pos S (by norm_num : (0 : ℝ) < 1 / 4) (half_pos hδ)).le
      have hN : (0 : ℝ) ≤ countND RW := by unfold countND; positivity
      have hL3 : (0 : ℝ) ≤ (S.L : ℝ) ^ (3 : ℝ) := Real.rpow_nonneg hL0.le _
      positivity) hBT
    have hr : retainedTripleResponseNorm Φ.U (fun _ => 1) β
        (op.green (retainedTripleCompress hG Zs (retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p)))).val ≤
        3 * BT * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ) := by
      refine hF.trans ?_
      unfold retainedTripleSetSourceNorm
      nlinarith only [h1, h2, h3, hB0]
    exact ⟨(retainedTripleResponseNorm_field_le _ _ hw0 β _).trans hr, hr⟩

end WalkFamilies
end CoreLean
