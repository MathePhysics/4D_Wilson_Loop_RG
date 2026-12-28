module

public import CoreLean.RemRowGeom
public import CoreLean.RemBprimeBound
public import CoreLean.RemBondHypQuad
public import CoreLean.RemBprimeMem
public import CoreLean.RemDtGauge
public import CoreLean.RemRowsGauge

@[expose] public section

/-! # The covariance of the rows of the constraint field under complex gauge transformations

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair": "The maps of the unit lattice are
covariant under the complex gauge transformations (Lemma `lem:unit-maps`(iv)), so that `𝔟(q^v; Ad_va) = Ad_v𝔟(q; a)`",
for the transformation `v` of `lem:domain-pair`(v) with `‖Ad_v^{±1}‖ ⩽ 16`. The rows `𝔟` are formed from
`B' = CB̃ − hD̃(CB̃)`; `C` and `h` are linear in the transports, and `D̃` is the fixed point of a map built from them,
covariant for every gauge transformation under which its argument and its value stay in the ball of the fixed point
(`Dt_gauge`). For `‖Ad_{w(z)}Y‖ ⩽ K‖Y‖` this holds at the radius `a₇/K` (`normC_AdF_le`, `Dt_gauge_C`).
The same holds then for `B'` at the central bonds of the cubes and for the rows `𝔟` on `Z(σ)`, at quadruples `Φ` and
`Φ^u` both admissible, for `u` with values in `G^c` and `‖Ad_{u(z)}‖ ⩽ K` (`central_Bprime_cube_gauge_C`,
`rows_quad_gauge_C`, the proofs of `central_Bprime_cube_gauge` and `rows_quad_gauge` with `Dt_gauge_C` in place of
`Dt_gauge_G`).
* `normC_AdF_le`, `Dt_gauge_C`, `central_Bprime_cube_gauge_C`, `rows_quad_gauge_C`. -/

open Matrix NormedSpace Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  RelativeAverage StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n] {h : ℕ}

/-- **`normC(Ad_wB) ⩽ K normC(B)`** for `‖Ad_{w(z)}Y‖ ⩽ K‖Y‖`. -/
theorem normC_AdF_le {y : Site n} {μ : Fin 4} {w : Site n → GLN} {K : ℝ} (hK : 0 ≤ K)
    (hw : ∀ z (Y : Mat), ‖Ad (w z) Y‖ ≤ K * ‖Y‖) (B : Form1 N n) :
    normC y h μ (AdF w B) ≤ K * normC y h μ B := by
  unfold normC
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg _))).2 fun ν =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg _))).2 fun z => ?_
  have hle : ‖restrictC y h μ B ν z‖ ≤ ‖restrictC y h μ B‖ :=
    (norm_le_pi_norm (restrictC y h μ B ν) z).trans (norm_le_pi_norm (restrictC y h μ B) ν)
  by_cases hb : BondBc y h μ ν z
  · rw [restrictC_of_bond hb]
    have := restrictC_of_bond (Y := B) hb
    calc ‖AdF w B ν z‖ = ‖Ad (w z) (B ν z)‖ := rfl
      _ ≤ K * ‖B ν z‖ := hw z _
      _ ≤ K * ‖restrictC y h μ B‖ := by rw [← this]; exact mul_le_mul_of_nonneg_left hle hK
  · rw [restrictC_of_not_bond hb, norm_zero]
    exact mul_nonneg hK (norm_nonneg _)

/-- **`D̃` is covariant under a complex gauge transformation** with `‖Ad_w‖ ⩽ K`, `K ⩾ 1`, at the radius `a₇/K`. -/
theorem Dt_gauge_C [NeZero N] {G : GaugeGroup N} {rM : ℝ} (hrM : 0 < rM) {y : Site n} {μ : Fin 4}
    {V : Config N n} {w u₁ u₂ : Site n → GLN} {A₁ A₂ : Form1 N n} {K : ℝ} (hK : 1 ≤ K)
    (hw : ∀ z (Y : Mat), ‖Ad (w z) Y‖ ≤ K * ‖Y‖)
    (H₁ : BondHyp G h rM y μ V u₁ A₁) (H₂ : BondHyp G h rM y μ (V.gauge w) u₂ A₂) (B : Form1 N n)
    (hB : K * normC y h μ B ≤ a7 h rM) (hB2 : K * (Cul h rM * normC y h μ B ^ 2) ≤ a7 h rM) :
    Dt (V.gauge w) y μ h (a7 h rM) (AdF w B) = Ad (w y) (Dt V y μ h (a7 h rM) B) := by
  have hK0 : 0 ≤ K := by linarith
  have hn0 : 0 ≤ normC y h μ B := norm_nonneg _
  have hB1 : normC y h μ B ≤ a7 h rM := le_trans (le_mul_of_one_le_left hn0 hK) hB
  refine Dt_gauge hrM H₁ H₂ B hB1 ((normC_AdF_le hK0 hw B).trans hB) ?_
  calc ‖Ad (w y) (Dt V y μ h (a7 h rM) B)‖ ≤ K * ‖Dt V y μ h (a7 h rM) B‖ := hw y _
    _ ≤ K * (Cul h rM * normC y h μ B ^ 2) := mul_le_mul_of_nonneg_left (Dt_bound H₁ hrM B hB1) hK0
    _ ≤ a7 h rM := hB2

end RetainedUnit
end CoreLean

open scoped Matrix.Norms.L2Operator


namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge RelativeAverage

/-- **`B'` at the central bond of a cube: in `𝔤^c` and covariant** under a gauge transformation with values in `G`
which keeps the quadruple in `𝔔(□, 0)`. -/
theorem central_Bprime_cube_gauge_C {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) → ∀ (hG : G.LieInput)
      (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      ∀ {K : ℝ}, 1 ≤ K → (∀ z (Y : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u z) Y‖ ≤ K * ‖Y‖) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
        (hcO : ∀ c ∈ cset, c ∈ cO S n) (c₀ : Fin 4 × CoarseL (hS S) S.mT S.k n) (hc₀ : c₀ ∈ cset),
      ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR), (toDomainsDirichlet _ hM hR hD).InD q →
      Quad.move U v ∈ 𝔔 q 0 → (Quad.move U v).gauge u ∈ 𝔔 q 0 →
      (∀ c' (hc' : c' ∈ cO S n), (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
          (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
        LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c', hc'⟩) ∈ enl (S := walkSeq S n mw hmw hC) q 5) →
      ∀ Bt : Form1 N (nn (hS S) S.mT S.k n), (∀ ν z, Bt ν z ∈ G.lieC) →
      K * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖) ≤ a7 (hS S) rM →
      K * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖) ^ 2) ≤ a7 (hS S) rM →
      BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) Bt (cb (hS S) S.mT S.k n c₀).1
          (cb (hS S) S.mT S.k n c₀).2 ∈ G.lieC ∧
      BprimeW cset bset rM (Vq (hS S) S.mT S.k ((Quad.move U v).gauge u).U n)
          (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) Bt) (cb (hS S) S.mT S.k n c₀).1 (cb (hS S) S.mT S.k n c₀).2 =
        Ad (u (SFCov.ups (hS S) S.mT S.k n (cb (hS S) S.mT S.k n c₀).2))
          (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) Bt (cb (hS S) S.mT S.k n c₀).1
            (cb (hS S) S.mT S.k n c₀).2) := by
  have hh : 1 ≤ h := by omega
  obtain ⟨c₂, Cb, hc₂, hCb, hBd⟩ := Bprime_central_small_bound G hGc hN h h28 rM hrM
  obtain ⟨c₃, hc₃, HB⟩ := bondHyp_of_QSmall G hGc hN h hh rM hrM
  obtain ⟨rl, hrl, -, hL⟩ := log_mem_lie G hGc
  have hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ rl →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie := fun W hW hWr =>
    (hL W hW rl hWr le_rfl).1
  refine ⟨min c₂ c₃, Cb, lt_min hc₂ hc₃, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 RW 𝔔 h𝔔 hG U v u K hK hu cset bset hcO c₀ hc₀ q hq hΦ hΦu
    hfe Bt hBt hBa hBa2
  have hn4 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  have hQ3 : ∀ Ψ ∈ 𝔔 q 0, Ψ ∈ QSmall G c₃ 9 q := fun Ψ hΨ => qSmall_mono_c (min_le_right _ _) (h𝔔 q hΨ)
  -- `BondHyp` at `Mⁿ(Φ.U)` and at `Mⁿ(Φ^u.U)` at `c₀` and its neighbours
  have hH : ∀ Ψ ∈ 𝔔 q 0, ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      ∃ (w : Site (nn (hS S) S.mT S.k n) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A' : Form1 N (nn (hS S) S.mT S.k n)),
        BondHyp G (hS S) rM (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (Vq (hS S) S.mT S.k Ψ.U n) w A' :=
    fun Ψ hΨ c' hc' hr => HB S hSh hn mw hmw hC hD hlev hR2 hRM hML (r := 5) (by norm_num) (by omega) q hq Ψ
      (hQ3 Ψ hΨ) ⟨c', hcO c' hc'⟩ (hfe c' (hcO c' hc') hr)
  -- the smallness of `CB̃` at `c₀`
  have hsm : ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      ∃ (Q : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
        (U0 : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (B : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) (α α₁ : ℝ), 0 ≤ α ∧ 0 ≤ α₁ ∧ α + α₁ < c₂ ∧
        SmallWith G (walkSeq S n mw hmw hC) n Q U0 B α α₁ ∧
        (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (Quad.move U v).U μ x = AverageHolo.moveC U0 B μ x) ∧
        (⋃ z ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S), blockN S n z) ⊆ Q := by
    intro c' hc' hr
    obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB0, hSW, hbox⟩ := bond_small_of_admissible G S hn mw hmw hC hD hlev
      hR2 hRM hML (r := 5) (by norm_num) (by omega) q hq (Quad.move U v)
      (qSmall_mono_c (min_le_left _ _) (h𝔔 q hΦ)) ⟨c', hcO c' hc'⟩ (hfe c' (hcO c' hc') hr)
    exact ⟨_, U0, B, α, α₁, hα, hα₁, hαc, hSW, hUB0, hbox⟩
  have hX := (hBd (walkSeq S n mw hmw hC) hSh hlev hn (Quad.move U v).U cset bset hc₀ hsm Bt).1
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hX0 : 0 ≤ (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖Bt‖ := (norm_nonneg _).trans hX
  have hCs := hX.trans ((le_mul_of_one_le_left hX0 hK).trans hBa)
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  obtain ⟨w₁, A₁, H₁⟩ := hH _ hΦ c₀ hc₀ (Or.inl rfl)
  obtain ⟨w₂, A₂, H₂⟩ := hH _ hΦu c₀ hc₀ (Or.inl rfl)
  refine ⟨BprimeW_mem_central hG hGc hrl hLog hrM hn hn4 cset bset _ hBt hc₀ H₁
    (fun c' hc' hb => hH _ hΦ c' hc' (Or.inr hb)) hCs, ?_⟩
  -- the covariance: `Mⁿ(Φ^u.U) = Mⁿ(Φ.U)^w`, and `D̃` at `c₀` is covariant
  have hV : Vq (hS S) S.mT S.k ((Quad.move U v).gauge u).U n =
      (Vq (hS S) S.mT S.k (Quad.move U v).U n).gauge (u ∘ SFCov.ups (hS S) S.mT S.k n) :=
    Vq_gauge (hS S) S.mT S.k (Quad.move U v).U u hn.le
  rw [hV] at H₂ ⊢
  refine BprimeW_gauge_at cset bset hn4 rM _ _ Bt (cb (hS S) S.mT S.k n c₀) fun c hc he => ?_
  obtain rfl : c = c₀ := cb_injective hn he
  exact RetainedUnit.Dt_gauge_C hrM hK (fun z Y => hu _ Y) H₁ H₂ _
    ((mul_le_mul_of_nonneg_left hX hK0).trans hBa)
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hX 2) hCul) hK0).trans
      hBa2)

theorem rows_quad_gauge_C {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1)
    (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ ((((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := (walkSeq S n mw hmw hC)) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) → ∀ (hG : G.LieInput) {m : ℕ} {Yc σ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
      (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      (∀ x, u x ∈ G.complexified) → ∀ {K : ℝ}, 1 ≤ K → (∀ z (Y : Matrix (Fin N) (Fin N) ℂ), ‖Ad (u z) Y‖ ≤ K * ‖Y‖) →
      Admissible hD RW 𝔔 (YSigma (S := (walkSeq S n mw hmw hC)) m n Yc σ) (Quad.move U v) →
      Admissible hD RW 𝔔 (YSigma (S := (walkSeq S n mw hmw hC)) m n Yc σ) ((Quad.move U v).gauge u) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → ∀ (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)), (∀ ν z, A ν z ∈ G.lieC) →
      K * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖) ≤ a7 (hS S) rM →
      K * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖) ^ 2) ≤ a7 (hS S) rM →
      rowsOf (ZSigma (S := (walkSeq S n mw hmw hC)) hD m n Yc σ)
          (rowsQ S n mw hmw hC hG cset bset rM g ((Quad.move U v).gauge u)
            (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A)) =
        rowAd (ZSigma (S := (walkSeq S n mw hmw hC)) hD m n Yc σ) u
          (rowsOf (ZSigma (S := (walkSeq S n mw hmw hC)) hD m n Yc σ) (rowsQ S n mw hmw hC hG cset bset rM g (Quad.move U v) A)) := by
  obtain ⟨c, Cb, hc, hCb, H⟩ := central_Bprime_cube_gauge_C G hGc hN h h28 rM hrM
  refine ⟨c, Cb, hc, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 RW 𝔔 h𝔔 hG m Yc σ U v u hGC K hK hu hadm hadmu cset bset hcO g A
    hA hAs hAs2
  have hgA : ∀ ν z, ((g : ℂ) • A) ν z ∈ G.lieC := fun ν z => (G.lieCSubmodule hG).smul_mem _ (hA ν z)
  have hsm : (g : ℂ) • AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A = AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) ((g : ℂ) • A) :=
    (CoreLean.RetainedUnit.AdF_smul_form _ _ _).symm
  funext cv
  show rowsQ S n mw hmw hC hG cset bset rM g ((Quad.move U v).gauge u) (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A)
      cv.val = Ad (u (LayerBump.initialFine (walkSeq S n mw hmw hC) cv.val)) (rowsQ S n mw hmw hC hG cset bset rM g (Quad.move U v) A cv.val)
  -- the value of `B'` at the bond of a row of scale `n`: in `𝔤^c` and covariant
  have hrow : cv.val.scale = n →
      BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) ((g : ℂ) • A) cv.val.1.2.2
        (crd S n cv.val.1.2.1) ∈ G.lieC ∧
      BprimeW cset bset rM (Vq (hS S) S.mT S.k ((Quad.move U v).gauge u).U n)
          ((g : ℂ) • AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) cv.val.1.2.2 (crd S n cv.val.1.2.1) =
        Ad (u (LayerBump.initialFine (walkSeq S n mw hmw hC) cv.val))
          (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) ((g : ℂ) • A) cv.val.1.2.2
            (crd S n cv.val.1.2.1)) := by
    intro hsc
    have hpt := ups_crd_row S n mw hmw hC hn cv.val hsc
    rw [hsm]
    by_cases hz : (cv.val.1.2.2, crd S n cv.val.1.2.1) ∈
        cb (hS S) S.mT S.k n '' (cset : Set (Fin 4 × CoarseL (hS S) S.mT S.k n))
    · obtain ⟨c₀, hc₀m, e⟩ := hz
      have hc₀ : c₀ ∈ cset := Finset.mem_coe.1 hc₀m
      have hZ : (lbc hn ⟨c₀, hcO c₀ hc₀⟩).val.2.1 ∈ ZSigma (S := (walkSeq S n mw hmw hC)) hD m n Yc σ := by
        rw [lbc_eq_of_row hn ⟨c₀, hcO c₀ hc₀⟩ cv.val hsc e]
        exact cv.prop
      obtain ⟨q, hq, h9, hfe⟩ := central_row_cube mw hmw hC hn hlev (three_L_le S hML) (by omega)
        ⟨c₀, hcO c₀ hc₀⟩ hZ
      obtain ⟨hm, hcov⟩ := H S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) 𝔔 h𝔔 hG U v u hK hu cset bset hcO c₀
        hc₀ q hq (hadm q 0 hq (Nat.zero_le _) h9) (hadmu q 0 hq (Nat.zero_le _) h9) hfe ((g : ℂ) • A) hgA hAs hAs2
      rw [e] at hm hcov
      refine ⟨hm, hcov.trans ?_⟩
      rw [hpt]
    · refine ⟨BprimeW_mem_not_central hG cset bset _ hgA hz, ?_⟩
      rw [BprimeW_apply_not_central cset bset rM _ _ hz, BprimeW_apply_not_central cset bset rM _ _ hz,
        restrictStarW_gauge]
      show Ad (u (SFCov.ups (hS S) S.mT S.k n (crd S n cv.val.1.2.1))) _ = _
      rw [hpt]
  exact rowsQ_gauge S n mw hmw hC hG cset bset rM g (Quad.move U v) u A _ cv.val (hGC _)
    (fun hsc => (hrow hsc).2) (fun hsc => (hrow hsc).1)

end WalkFamilies
end CoreLean
