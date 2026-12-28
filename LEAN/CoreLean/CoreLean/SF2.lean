module

public import CoreLean.ParamFinalG
public import CoreLean.SF1

@[expose] public section

/-! # `lem:step-field`(i)

BALABAN_CORE.tex, `lem:step-field`(i), in the setting of `prop:parameter-field` (the conclusions `PFConclusions` of
`parameter_field`, with the rate `δ₅ = θ/2`): for `𝔟` vanishing outside the bonds of `𝖻(𝒪)` (bonds of the layer `n`
whose first ends are points of the layer `n`), `𝓗° = ℋ_n(s; 𝔟) − ℋ_n(s; 0)` is holomorphic in `s`, `𝔟`, and the
quadruple, vanishes outside `Z(σ)` and at `𝔟 = 0`, is covariant as in (vi), and
`‖𝓗°‖_y + a_j²[∇_𝐔𝓗°]_{β;y} ≤ (1/5)η₀ω^{max{0, n−j−1}}` (`eq:step-field-block`), `ω = e^{−½δ₅RM}` (`ω_M = e^{−(27/2)δ₅M}` on the walk sequence,
where `RM_w = 27M`), `η₀ = 20C₁₉c₁(½, δ₅)e^{112κ₁}B`,
`B ≥ ‖𝔟‖_{∞,(−1)} = sup a_c‖𝔟(c)‖` (the bound by `step_field_sum_le`; the left side is `yNorm`).
* `step_field_i`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

/-- **`lem:step-field`(i)** (see the module documentation). -/
theorem step_field_i {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus} {κp β B δ θ ccube cE γ : ℝ}
    {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW} {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    {ω0 : I0 → RWalk hD RW} {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1}
    {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hC : 0 ≤ C₁₉) (hL : 2 ≤ S.L) (hθ : 0 < θ)
    (hr : S.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (σ : Finset Torus) (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
    (U : Config N (SequenceAverages.N0 S)) (t : σ → ℂ) (v : Q4) (hv : LieCQuad G v)
    (hanti : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v)) (ht : ∀ c, ‖t c‖ < Real.exp κp)
    (𝔟 : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat) (h𝔟l : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) 𝔟 ≤ c₁₂)
    (hlayer : ∀ c, 𝔟 c ≠ 0 → c.val.scale = n ∧ (S.toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb) (hBb : ∀ c, c.val.ac * ‖𝔟 c‖ ≤ Bb) :
    let Zs := ZSigma hD m n Yc σ
    let s := extendParam σ t
    let Φ := Quad.move U v
    let ℋ := fun 𝔟' => paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ s Φ 𝔟'
    -- the support and the value at `𝔟 = 0`
    (∀ μ x, S.ef x ∉ Zs → ((ℋ 𝔟).val - (ℋ 0).val) μ x = 0) ∧
    -- the holomorphy in `s`, `𝔟`, and the quadruple
    (∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (τ : W →L[ℂ] (σ → ℂ))
      (φ : W →L[ℂ] Q4) (χ : W →L[ℂ] (retainedTripleSetRows (S := S) Zs → Mat)), (∀ w, LieCQuad G (v + φ w)) →
      (∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x) →
      AnalyticAt ℂ (fun w => paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ (t + τ w))
        (Quad.move U (v + φ w)) (𝔟 + χ w) - paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅
        (extendParam σ (t + τ w)) (Quad.move U (v + φ w)) 0) 0) ∧
    -- the covariance
    (∀ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.complexified) → (∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) →
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ) (Φ.gauge u) →
      16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm Zs (fun _ => 1) 𝔟 ≤ c₁₂ →
      (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ s (Φ.gauge u) (rowAd Zs u 𝔟)).val -
        (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ s (Φ.gauge u) 0).val =
        AdF1 u ((ℋ 𝔟).val - (ℋ 0).val)) ∧
    -- `eq:step-field-block`
    (∀ y : Bp S, yNorm Φ.U β ((ℋ 𝔟).val - (ℋ 0).val) y ≤
      1 / 5 * (20 * C₁₉ * S.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * Bb) *
        Real.exp (-(1 / 2 * (θ / 2) * (S.R * S.L ^ S.mM : ℕ))) ^ (n - (S.toDomSeq).sc y.1 - 1)) := by
  intro Zs s Φ ℋ
  obtain ⟨-, hiii, hhol, -, hdecay, hcov, -⟩ := hPF σ hσ U t v hv hanti hadm ht
  have h0l : ∀ c, (0 : retainedTripleSetRows (S := S) Zs → Mat) c ∈ G.lieC := fun _ => (G.lieCSubmodule hG).zero_mem
  have hnn : ∀ f : retainedTripleSetRows (S := S) Zs → Mat, 0 ≤ retainedTripleSetLayerNorm Zs (fun _ => 1) f :=
    fun f => Real.sSup_nonneg fun x ⟨c, hc⟩ => by
      rw [hc]; exact mul_nonneg (by unfold retainedAverageLayerWeight; exact mul_nonneg zero_le_one (Real.rpow_nonneg c.val.ac_pos.le _)) (norm_nonneg _)
  have hz : retainedTripleSetLayerNorm Zs (fun _ => 1) (0 : retainedTripleSetRows (S := S) Zs → Mat) = 0 := by
    refine le_antisymm ?_ (hnn 0)
    unfold retainedTripleSetLayerNorm
    exact Real.sSup_nonpos fun x ⟨c, hc⟩ => by rw [hc]; simp
  have hc12 : 0 ≤ c₁₂ := le_trans (mul_nonneg (Real.exp_pos _).le (hnn 𝔟)) h𝔟s
  have hnb0 : Real.exp (112 * κp) * retainedTripleSetLayerNorm Zs (fun _ => 1)
      (0 : retainedTripleSetRows (S := S) Zs → Mat) ≤ c₁₂ := by rw [hz, mul_zero]; exact hc12
  refine ⟨fun μ x hx => ?_, fun W _ _ _ τ φ χ hφ hφa => ?_, fun u hu hu16 hadmu h16 => ?_, fun y => ?_⟩
  · rw [Pi.sub_apply, Pi.sub_apply, ((hiii 𝔟 h𝔟l h𝔟s).1 μ x hx), ((hiii 0 h0l hnb0).1 μ x hx), sub_zero]
  · have h1 := hhol W τ φ χ hφ hφa 𝔟 h𝔟l h𝔟s
    have h2 := hhol W τ φ 0 hφ hφa 0 h0l hnb0
    simp only [zero_apply, add_zero] at h2
    exact h1.sub h2
  · have hE := Real.exp_pos (112 * κp)
    have h16' : 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm Zs (fun _ => 1)
        (0 : retainedTripleSetRows (S := S) Zs → Mat) ≤ c₁₂ := by rw [hz, mul_zero]; exact hc12
    have e1 := hcov u hu hu16 hadmu 𝔟 h𝔟l h16
    have e2 := hcov u hu hu16 hadmu 0 h0l h16'
    have hr0 : rowAd Zs u (0 : retainedTripleSetRows (S := S) Zs → Mat) = 0 := by
      funext c; simp [rowAd, Ad]
    rw [hr0] at e2
    rw [e1, e2]
    funext μ x
    simp only [AdF1, Pi.sub_apply, Ad_sub]
    rfl
  · have hd := hdecay 𝔟 0 h𝔟l h0l h𝔟s hnb0 y
    have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
    have hsum := step_field_sum_le hL hRM (δ₅ := θ / 2) (by positivity) hr
      (fun c : retainedTripleSetRows (S := S) Zs => c.val) Subtype.val_injective n (fun c => ‖𝔟 c‖)
      (fun _ => norm_nonneg _) (fun c hc => hlayer c (by simpa using hc)) hBb0 hBb y
    have heq : ∑ c ∈ Finset.univ.filter (fun c => 𝔟 c ≠ (0 : retainedTripleSetRows (S := S) Zs → Mat) c),
        Real.exp (-(θ / 2 * dB S (layerInitialCenter c.val) y)) * c.val.ac *
          ‖𝔟 c - (0 : retainedTripleSetRows (S := S) Zs → Mat) c‖ =
        ∑ c ∈ Finset.univ.filter (fun c : retainedTripleSetRows (S := S) Zs => ‖𝔟 c‖ ≠ 0),
          Real.exp (-(θ / 2 * dB S (layerInitialCenter c.val) y)) * c.val.ac * ‖𝔟 c‖ := by
      refine Finset.sum_congr (Finset.filter_congr fun c _ => by simp) fun c _ => by simp
    rw [heq] at hd
    have hE := Real.exp_pos (112 * κp)
    calc _ ≤ _ := hd
      _ ≤ C₁₉ * Real.exp (112 * κp) * (4 * S.toContSeq.c1 (1 / 2) (θ / 2) * Bb *
          Real.exp (-(1 / 2 * (θ / 2) * (S.R * S.L ^ S.mM : ℕ))) ^ (n - (S.toDomSeq).sc y.1 - 1)) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hE.le)
      _ = _ := by ring

end WalkFamilies
end CoreLean
