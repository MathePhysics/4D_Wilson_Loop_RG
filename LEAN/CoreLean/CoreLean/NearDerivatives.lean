module

public import CoreLean.NearDerivIIIComplex
public import CoreLean.NearDerivIV
public import CoreLean.NearDerivI
public import CoreLean.Logarithm
public import CoreLean.RetainedWard
public import CoreLean.NearDerivWard

@[expose] public section

/-! # `prop:near-derivatives`

BALABAN_CORE.tex (`7b1bc7ee4571`), `prop:near-derivatives` (l. 8476–8556), on the objects of the core: for a union `Z` of
cubes of `π_{j−1}`, a chart of `thm:background-field` for its minimal sequence `𝖲_j` of the order `j ⩽ n` at the trivial
pair (`ZoneChart`), the field `𝓗` of the data and `𝓗_𝔤 = P ∘ 𝓗 ∘ ι` on the `𝔤^c`-valued data (`zoneHK`), and the term
`𝐄̃_X(B'') = 𝐄(X, (e^{ia₀𝓗(B'')}, J(e^{ia₀𝓗(B'')}))|_X, z)` (`nearTerm`) for `X ∈ 𝐃_j` at the depth `½Ma_n` in `Z` (which
holds for `X ⊂ Z^{∼−1}`, `zone_far_half`):

(i) `near_i_core`; (ii), (iv), (v) `near_comp_bounds`; (vi) `zoneHK_two_radii`; (iii) the real invariance
`near_real_invariance` and the complex invariance `complex_inv_core`, from the real one by `lem:real-points`(i) in `B` and
in `λ`. The step from the real data to the real gauge transformations of the vertices: for `𝔤`-valued `λ`, `B` the product
`e^{iλ(c₋)}e^{iB(c)}e^{−iλ(c₊)}` lies in `G` near `id`, so that `T_λB(c)` lies in `𝔤` (`lem:logarithm`(ii), `TvB_real`), and
the data `e^{iT_λB}` are the transform of `e^{iB}` by `e^{iλ}` (`TvB_mem`, the trivial data being `1`, `zoneV0_one`).

The constants: `a₆` of the statement is the smaller of that of `prop:space-stability`(ii) and the numbers which make
`2c₂₀min{α₀, α₁}` at most the radius `r₃` of the real invariance and `c₂₀min{α₀, α₁}/16` at most the radius of
`lem:logarithm`(ii) and `1/1536`; `δ₆ = ½δ₂`. The decay of (ii) is stated with the weight of every direction `B_{i₀}`
(`supportDist`, the `ℓ^∞` distance in the unit `a_j`), the core's `max_i` being the case of the farthest direction; the set
`N_X` of (iv), (vi) is that of the bonds whose first end is within `½Ma_n` of the set, which the core's contains. The
complex invariance of (iii) is stated in the form `𝐄̃_X(W) = 𝐄̃_X(B'')` for `𝔤^c`-valued `W = T_λB''`,
`‖λ‖, ‖B''‖ ⩽ c₂₀min{α₀, α₁}/32`, the form of `lem:near-cancellation`(a).
* `TvB_real`, `zoneV0_one`, `near_derivatives` (with (iii): `lem:ward` applies to `E^{(m)}`, `ward_of_invariance`). -/

open Set Filter Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`T_λB` is real for real `λ`, `B`**, at the norms below a number `s_G` which depends on `G` only. -/
theorem TvB_real (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) :
    ∃ sG : ℝ, 0 < sG ∧ sG ≤ 1 / 1536 ∧ ∀ (T : SeqDom) (lam : Site (SequenceAverages.N0 T) → Mat) (B : LBond T → Mat),
      (∀ x, lam x ∈ G.lie) → (∀ c, B c ∈ G.lie) → ∀ s, 0 ≤ s → s ≤ sG → ‖lam‖ ≤ s → ‖B‖ ≤ s →
        ∀ c, TvB T lam B c ∈ G.lie := by
  obtain ⟨-, ⟨r, hr0, hr1, hch⟩, -, -⟩ := Logarithm.logarithm G hGc
  refine ⟨min (1 / 1536) (r / 12), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro T lam B hl hB s hs0 hsG hls hBs c
  have hs1536 : 1536 * s ≤ 1 := by
    have := hsG.trans (min_le_left _ _); linarith only [this]
  have hsr : 12 * s ≤ r := by
    have := hsG.trans (min_le_right _ _); linarith only [this]
  have hlC : ∀ x, lam x ∈ G.lieC := fun x => G.lie_subset_lieC (hl x)
  have hBC : ∀ c, B c ∈ G.lieC := fun c => G.lie_subset_lieC (hB c)
  obtain ⟨-, hn, he⟩ := TvB_mem hG T hlC hBC hs0 hls hBs hs1536 c
  -- the product lies in `G`
  have hexpG : ∀ A : Mat, A ∈ G.lie → expU (Complex.I • A) ∈ G.carrier := fun A hA => by
    have := hA.2 1
    simpa using this
  set U : Matˣ := expU (Complex.I • lam (bondMinus T c)) * expU (Complex.I • B c) *
    expU (Complex.I • (-lam (bondPlus T c))) with hU
  have hUG : U ∈ G.carrier :=
    G.carrier.mul_mem (G.carrier.mul_mem (hexpG _ (hl _)) (hexpG _ (hB c)))
      (hexpG _ (by have := G.smul_mem_lie (hl (bondPlus T c)) (-1); simpa using this))
  have hUv : (U : Mat) = NormedSpace.exp (Complex.I • TvB T lam B c) := by
    rw [he, hU]
    simp only [Units.val_mul, expU_val, smul_neg]
  -- `‖U − id‖ ⩽ 12s ⩽ r`
  have hUr : ‖(U : Mat) - 1‖ ≤ r := by
    rw [hUv]
    refine (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (Complex.I • TvB T lam B c)).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    have h6 : ‖TvB T lam B c‖ ≤ 1 := by linarith only [hn, hs1536]
    have hab := Real.abs_exp_sub_one_le (x := ‖TvB T lam B c‖) (by rw [abs_of_nonneg (norm_nonneg _)]; exact h6)
    rw [abs_of_nonneg (norm_nonneg _)] at hab
    have := le_abs_self (Real.exp ‖TvB T lam B c‖ - 1)
    linarith only [hab, this, hn, hsr]
  obtain ⟨A, hA, -, -, hAl⟩ := hch U hUG hUr
  have hT : TvB T lam B c = A := by
    unfold TvB
    have e : NormedSpace.exp (Complex.I • lam (bondMinus T c)) * NormedSpace.exp (Complex.I • B c) *
        NormedSpace.exp (-(Complex.I • lam (bondPlus T c))) = (U : Mat) := by
      rw [hU]; simp only [Units.val_mul, expU_val, smul_neg]
    rw [e, hAl, smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
  rw [hT]; exact hA

/-- **The trivial data of the chart are `1`.** -/
theorem zoneV0_one {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) : zoneV0 S Q Z j hj = 1 := by
  show layerData (zoneT S Q Z j hj) (supportedConfigValue (zoneT S Q Z j hj) _ (zoneOne S Q Z j hj)) = 1
  rw [zoneOne_value S Q Z hj]
  funext c
  simp only [layerData, RetainedGauge.averaged_oneC]
  rfl

open Classical in
/-- **`prop:near-derivatives`** (see the module documentation). -/
theorem near_derivatives (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ c₂₀ C₂₀ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < c₂₀ ∧ 0 < C₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)),
    -- (v): a function `F` of the field on a set `X'`, holomorphic and bounded by `S_F` where `‖·‖_{X'} ⩽ α₂`
    (∀ {X' : Set (Tor (ellT S.L S.mT))}, (∀ z ∈ X', ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) →
      ∀ {α₀ α₁ Sb : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
      ∀ F : (Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) → ℂ,
        (∀ A, xNorm hG X' j Q.βd A ≤ c₁₅ * min α₀ α₁ → AnalyticAt ℂ F A ∧ ‖F A‖ ≤ Sb) →
        2 * c₂₀ * min α₀ α₁ < Q.P.C_d * cubeEps S Q ∧
        (∀ B, ‖B‖ < 2 * c₂₀ * min α₀ α₁ → xNorm hG X' j Q.βd (zoneHK c B) ≤ c₁₅ * min α₀ α₁) ∧
        (∀ B, ‖B‖ < 2 * c₂₀ * min α₀ α₁ → AnalyticAt ℂ (F ∘ zoneHK c) B ∧ ‖F (zoneHK c B)‖ ≤ Sb) ∧
        (∀ m, 1 ≤ m → m ≤ 5 → ∀ B, ‖B‖ ≤ c₂₀ * min α₀ α₁ →
          ∀ (v : Fin m → LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) (i₀ : Fin m),
            ‖iteratedFDeriv ℂ m (F ∘ zoneHK c) B v‖ ≤ (C₂₀ / min α₀ α₁) ^ m * Sb *
              Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) X' j (v i₀)) * ∏ i, ‖v i‖) ∧
        (C₂₀ * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
          (∀ B, ‖restrictBonds (nearBonds (zoneT S Q Z j (hjn.trans hnk)) X' (gridSide S (S.L ^ S.mM) n / 2)) B‖ <
              2 * c₂₀ * min α₀ α₁ → ‖B‖ < 2 * (Q.P.C_d * cubeEps S Q / 4) →
            AnalyticAt ℂ (F ∘ zoneHK c) B ∧ ‖F (zoneHK c B)‖ ≤ Sb) ∧
          ∀ m, 1 ≤ m → m ≤ 5 → ∀ B,
            ‖restrictBonds (nearBonds (zoneT S Q Z j (hjn.trans hnk)) X' (gridSide S (S.L ^ S.mM) n / 2)) B‖ ≤
              c₂₀ * min α₀ α₁ → ‖B‖ ≤ Q.P.C_d * cubeEps S Q / 4 →
            ∀ (v : Fin m → LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) (i₀ : Fin m),
              ‖iteratedFDeriv ℂ m (F ∘ zoneHK c) B v‖ ≤ (C₂₀ / min α₀ α₁) ^ m * Sb *
                Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) X' j (v i₀)) * ∏ i, ‖v i‖)) ∧
    -- (vi)
    (∀ {X' : Set (Tor (ellT S.L S.mT))}, (∀ z ∈ X', ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) →
      ∀ B : LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG, ‖B‖ < Q.P.C_d * cubeEps S Q →
        xNorm hG X' j Q.βd (zoneHK c B) ≤ nearCH0 R₀.L P₀ *
          (‖restrictBonds (nearBonds (zoneT S Q Z j (hjn.trans hnk)) X' (gridSide S (S.L ^ S.mM) n / 2)) B‖ +
            Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j)) * ‖B‖)) ∧
    -- the terms: (i)–(iv)
    ∀ {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ (T : RegularTerms (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
      -- (i)
      (∀ m : ℕ, iteratedFDeriv ℂ m (nearTerm c T.E X z) 0 =
        (ftaylorSeries ℂ (movedTerm hG T.E X z) 0).taylorComp (ftaylorSeries ℂ (zoneHK c) 0) m) ∧
      -- (ii)
      2 * c₂₀ * min α₀ α₁ < Q.P.C_d * cubeEps S Q ∧
      (∀ B, ‖B‖ < 2 * c₂₀ * min α₀ α₁ → AnalyticAt ℂ (nearTerm c T.E X z) B ∧
        ‖nearTerm c T.E X z B‖ ≤ E₀ * Real.exp (-κ * linearSize S j X)) ∧
      (∀ m, 1 ≤ m → m ≤ 5 → ∀ B, ‖B‖ ≤ c₂₀ * min α₀ α₁ →
        ∀ (v : Fin m → LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) (i₀ : Fin m),
          ‖iteratedFDeriv ℂ m (nearTerm c T.E X z) B v‖ ≤ (C₂₀ / min α₀ α₁) ^ m *
            (E₀ * Real.exp (-κ * linearSize S j X)) *
            Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) X j (v i₀)) * ∏ i, ‖v i‖) ∧
      -- (iii), the real data
      (∀ B₁ B₂ : LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG,
        (∀ cb, (B₁ cb : Mat) ∈ G.lie) → (∀ cb, (B₂ cb : Mat) ∈ G.lie) →
        ‖B₁‖ < 2 * c₂₀ * min α₀ α₁ → ‖B₂‖ < 2 * c₂₀ * min α₀ α₁ →
        ∀ g : Site (SequenceAverages.N0 (zoneT S Q Z j (hjn.trans hnk))) → Matˣ, (∀ x, g x ∈ G.carrier) →
          (∀ cb, g (bondMinus _ cb) * expU (Complex.I • (B₁ cb : Mat)) * (g (bondPlus _ cb))⁻¹ =
            expU (Complex.I • (B₂ cb : Mat))) →
          nearTerm c T.E X z B₂ = nearTerm c T.E X z B₁) ∧
      -- (iii), the complex gauge transformations
      (∀ (lam : Site (SequenceAverages.N0 (zoneT S Q Z j (hjn.trans hnk))) → G.lieCSubmodule hG)
          (B : LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG),
        ‖lam‖ ≤ c₂₀ * min α₀ α₁ / 32 → ‖B‖ ≤ c₂₀ * min α₀ α₁ / 32 →
        ∀ W : LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG,
          (∀ cb, (W cb : Mat) = TvB _ (liftL hG lam) (dataL hG _ B) cb) →
          nearTerm c T.E X z W = nearTerm c T.E X z B) ∧
      -- (iii), Lemma `lem:ward` applies to `E^{(m)}` on the graph of the bonds of the layers
      (∃ W : Ward.WardData Mat (LBond (zoneT S Q Z j (hjn.trans hnk)))
          (Site (SequenceAverages.N0 (zoneT S Q Z j (hjn.trans hnk)))),
        W.mn = bondMinus _ ∧ W.pl = bondPlus _ ∧ W.gc = G.lieCSubmodule hG ∧
        ∀ (k : ℕ) (v : Fin k → LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG),
          W.D k (fun i => dataL hG _ (v i)) = iteratedFDeriv ℂ k (nearTerm c T.E X z) 0 v) ∧
      -- (iv)
      (C₂₀ * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
        (∀ B, ‖restrictBonds (nearBonds (zoneT S Q Z j (hjn.trans hnk)) X (gridSide S (S.L ^ S.mM) n / 2)) B‖ <
            2 * c₂₀ * min α₀ α₁ → ‖B‖ < 2 * (Q.P.C_d * cubeEps S Q / 4) →
          AnalyticAt ℂ (nearTerm c T.E X z) B ∧ ‖nearTerm c T.E X z B‖ ≤ E₀ * Real.exp (-κ * linearSize S j X)) ∧
        ∀ m, 1 ≤ m → m ≤ 5 → ∀ B,
          ‖restrictBonds (nearBonds (zoneT S Q Z j (hjn.trans hnk)) X (gridSide S (S.L ^ S.mM) n / 2)) B‖ ≤
            c₂₀ * min α₀ α₁ → ‖B‖ ≤ Q.P.C_d * cubeEps S Q / 4 →
          ∀ (v : Fin m → LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) (i₀ : Fin m),
            ‖iteratedFDeriv ℂ m (nearTerm c T.E X z) B v‖ ≤ (C₂₀ / min α₀ α₁) ^ m *
              (E₀ * Real.exp (-κ * linearSize S j X)) *
              Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) X j (v i₀)) * ∏ i, ‖v i‖) := by
  classical
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hFT⟩ := field_term_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₂₀, C₂₀, hc₂₀, hC₂₀, hCB⟩ := near_comp_bounds R₀ P₀ hP₀ ha₆ hc₁₅
  obtain ⟨r₃, hr₃, hRI⟩ := near_real_invariance G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨sG, hsG, hsG1, hTR⟩ := TvB_real G hG hGc
  obtain ⟨a₆', ha₆'d⟩ : ∃ a : ℝ, a = min a₆ (min (r₃ / (2 * c₂₀)) (16 * sG / c₂₀)) := ⟨_, rfl⟩
  have ha₆' : 0 < a₆' := by
    rw [ha₆'d]; exact lt_min ha₆ (lt_min (by positivity) (by positivity))
  refine ⟨a₆', c₁₅, c₂₀, C₂₀, ha₆', hc₁₅, hc₂₀, hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn Z hZ c
  have hj : j ≤ S.k := hjn.trans hnk
  have hSame' := hSame
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, eB₆, eB₆', eδ, -, -⟩ := hSame'
  have hSLr : (S.L : ℝ) = (R₀.L : ℝ) := by rw [hSL]
  have hCH : zoneCH S Q = nearCH0 R₀.L P₀ := by
    unfold zoneCH zoneC1 nearCH0 nearC1; rw [eB₆, eB₆', eδ, hSLr]
  refine ⟨fun {X'} hfar' α₀ α₁ Sb hα₀ hα₁ hα₀a hα₁a F hF => ?_, fun {X'} hfar' B hB => ?_, ?_⟩
  · -- (v)
    have hle : a₆' ≤ a₆ := by rw [ha₆'d]; exact min_le_left _ _
    exact hCB S Q hSL hSame hM hβd hnk hj1 hjn hfar' c hα₀ hα₁ (hα₀a.trans hle) (hα₁a.trans hle) F hF
  · -- (vi)
    have h := zoneHK_two_radii R₀ P₀ hP₀ Q hSL hSame hM hβd hnk hj1 hjn hfar' c hB (gridSide S (S.L ^ S.mM) n / 2)
    rw [hCH, eδ] at h
    exact h
  intro X hXl hfar α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz
  have hα₀6 : α₀ ≤ a₆ := hα₀a.trans (by rw [ha₆'d]; exact min_le_left _ _)
  have hα₁6 : α₁ ≤ a₆ := hα₁a.trans (by rw [ha₆'d]; exact min_le_left _ _)
  set mn := min α₀ α₁ with hmn
  have hmn0 : 0 < mn := lt_min hα₀ hα₁
  have hmna : mn ≤ a₆' := (min_le_left _ _).trans hα₀a
  have hmr₃ : 2 * c₂₀ * mn ≤ r₃ := by
    have : mn ≤ r₃ / (2 * c₂₀) := hmna.trans (by rw [ha₆'d]; exact (min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith only [this]
  have hmsG : c₂₀ * mn / 16 ≤ sG := by
    have : mn ≤ 16 * sG / c₂₀ := hmna.trans (by rw [ha₆'d]; exact (min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hc₂₀] at this; linarith only [this]
  -- the function of the field
  have hF : ∀ A, xNorm hG X j Q.βd A ≤ c₁₅ * mn →
      AnalyticAt ℂ (fieldTerm hG T.E X z) A ∧ ‖fieldTerm hG T.E X z A‖ ≤ E₀ * Real.exp (-κ * linearSize S j X) :=
    fun A hA => by
      obtain ⟨-, h2, h3, -⟩ := hFT S Q hSL hSame hϱ hM hj hα₀.le hα₁.le hα₀6 hα₁6 T X hXl z hz A
        (fieldBounds_of_xNormF S hA)
      exact ⟨h2, h3⟩
  obtain ⟨hrad, hxs, hAn, hD, hIV⟩ := hCB S Q hSL hSame hM hβd hnk hj1 hjn hfar c hα₀ hα₁ hα₀6 hα₁6 _ hF
  have hev : ∀ B, ‖B‖ < Q.P.C_d * cubeEps S Q →
      nearTerm c T.E X z =ᶠ[𝓝 B] fieldTerm hG T.E X z ∘ zoneHK c := fun B hBr => by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hBr)] with B' hB'
    exact nearTerm_eq c T.E X z (mem_ball_zero_iff.1 hB')
  have hAnT : ∀ B, ‖B‖ < 2 * c₂₀ * mn → AnalyticAt ℂ (nearTerm c T.E X z) B ∧
      ‖nearTerm c T.E X z B‖ ≤ E₀ * Real.exp (-κ * linearSize S j X) := fun B hB => by
    have hBr : ‖B‖ < Q.P.C_d * cubeEps S Q := hB.trans hrad
    obtain ⟨h1, h2⟩ := hAn B hB
    exact ⟨h1.congr (hev B hBr).symm, by rw [nearTerm_eq c T.E X z hBr]; exact h2⟩
  -- the real invariance at the data of the polydisc
  have hReal : ∀ B₁ B₂ : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG,
      (∀ cb, (B₁ cb : Mat) ∈ G.lie) → (∀ cb, (B₂ cb : Mat) ∈ G.lie) →
      ‖B₁‖ < 2 * c₂₀ * mn → ‖B₂‖ < 2 * c₂₀ * mn →
      ∀ g : Site (SequenceAverages.N0 (zoneT S Q Z j hj)) → Matˣ, (∀ x, g x ∈ G.carrier) →
        (∀ cb, g (bondMinus _ cb) * expU (Complex.I • (B₁ cb : Mat)) * (g (bondPlus _ cb))⁻¹ =
          expU (Complex.I • (B₂ cb : Mat))) →
        nearTerm c T.E X z B₂ = nearTerm c T.E X z B₁ := fun B₁ B₂ hB₁ hB₂ hB₁n hB₂n g hg hrel => by
    have hp₁ : restrictPair S X (zoneE c (dataL hG _ B₁)) (current (aC S) hG (zoneE c (dataL hG _ B₁))) ∈
        pairSpace₂ Q j X α₀ α₁ := by
      have h := (hFT S Q hSL hSame hϱ hM hj hα₀.le hα₁.le hα₀6 hα₁6 T X hXl z hz (zoneHK c B₁)
        (fieldBounds_of_xNormF S (hxs B₁ hB₁n))).1
      rw [zoneE_eq c (hB₁n.trans hrad)]
      exact h
    refine hRI S Q hSL hSame hϱ hM hnk hj1 hjn hZ hXl hfar c T z hz B₁ B₂ hB₁ hB₂
      (hB₁n.le.trans hmr₃) (hB₂n.le.trans hmr₃) (hB₁n.trans hrad) (hB₂n.trans hrad) hp₁ g hg ?_
    funext cb
    rw [zoneV0_one]
    simp only [gaugeLayerData, retainedBackgroundMovedData, Pi.one_apply, mul_one]
    exact hrel cb
  -- (iii), the complex gauge transformations
  have hCx : ∀ (lam : Site (SequenceAverages.N0 (zoneT S Q Z j hj)) → G.lieCSubmodule hG)
      (B : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG),
      ‖lam‖ ≤ c₂₀ * mn / 32 → ‖B‖ ≤ c₂₀ * mn / 32 → ∀ W : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG,
        (∀ cb, (W cb : Mat) = TvB _ (liftL hG lam) (dataL hG _ B) cb) →
        nearTerm c T.E X z W = nearTerm c T.E X z B := fun lam B hl hB W hW => by
    set s := c₂₀ * mn / 16 with hsd
    have hs0 : 0 < s := by positivity
    have hs1536 : 1536 * s ≤ 1 := by linarith only [hmsG, hsG1]
    have hsρ : 6 * s < 2 * c₂₀ * mn := by rw [hsd]; nlinarith only [hc₂₀, hmn0]
    have hRs : ∀ lam' : Site (SequenceAverages.N0 (zoneT S Q Z j hj)) → Mat, (∀ x, lam' x ∈ G.lie) → ‖lam'‖ < s →
        ∀ B' : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG, (∀ cb, (B' cb : Mat) ∈ G.lie) → ‖B'‖ < s →
          nearTerm c T.E X z (projL hG (TvB _ lam' (dataL hG _ B'))) = nearTerm c T.E X z B' := by
      intro lam' hl' hls' B' hB' hBs'
      have hl'C : ∀ x, lam' x ∈ G.lieC := fun x => G.lie_subset_lieC (hl' x)
      have hB'C : ∀ cb, dataL hG _ B' cb ∈ G.lieC := fun cb => G.lie_subset_lieC (hB' cb)
      have hB's : ‖dataL hG _ B'‖ ≤ s := (norm_dataL hG _ B').le.trans hBs'.le
      have hTm := TvB_mem hG _ hl'C hB'C hs0.le hls'.le hB's hs1536
      have hTv : liftL hG (projL hG (TvB _ lam' (dataL hG _ B'))) = TvB _ lam' (dataL hG _ B') :=
        liftL_projL hG fun cb => (hTm cb).1
      have hTnorm := norm_projL_TvB hG _ hl'C hB'C hs0.le hls'.le hB's hs1536
      refine hReal B' _ hB' (fun cb => ?_) (by linarith only [hBs', hsρ, hs0])
        (by linarith only [hTnorm, hsρ]) (fun x => expU (Complex.I • lam' x)) (fun x => by
          have := (hl' x).2 1
          simpa using this) (fun cb => ?_)
      · show (lieCProj hG (TvB _ lam' (dataL hG _ B') cb) : Mat) ∈ G.lie
        rw [lieCProj_coe hG (hTm cb).1]
        exact hTR _ lam' (dataL hG _ B') hl' hB' s hs0.le (by linarith only [hmsG]) hls'.le hB's cb
      · refine Units.ext ?_
        have h1 : ((projL hG (TvB _ lam' (dataL hG _ B')) cb : G.lieCSubmodule hG) : Mat) =
            TvB _ lam' (dataL hG _ B') cb := congrFun hTv cb
        rw [h1]
        simp only [Units.val_mul, expU_val, RetainedWard.expU_inv_val]
        rw [(hTm cb).2.2]
        rfl
    have hinv := complex_inv_core hG _ hGc (nearTerm c T.E X z) hs0 hs1536 hsρ (fun B' hB' => (hAnT B' hB').1) hRs
      lam (by linarith only [hl, hs0, hsd]) B (by linarith only [hB, hs0, hsd])
    have hWp : projL hG (TvB _ (liftL hG lam) (dataL hG _ B)) = W := by
      rw [show TvB _ (liftL hG lam) (dataL hG _ B) = liftL hG W from funext fun cb => (hW cb).symm, projL_liftL]
    rw [hWp] at hinv
    exact hinv
  refine ⟨near_i_core c T.E X z Q.βd_pos.le Q.βd_lt_one.le (mul_pos hc₁₅ hmn0) (fun A hA => ?_), hrad, hAnT,
    fun m hm1 hm5 B hB v i₀ => ?_, hReal, hCx, ?_, fun hyp => ⟨fun B hBN hB => ?_,
      fun m hm1 hm5 B hBN hB v i₀ => ?_⟩⟩
  · obtain ⟨-, h2, -, h4⟩ := hFT S Q hSL hSame hϱ hM hj hα₀.le hα₁.le hα₀6 hα₁6 T X hXl z hz A
      (fieldBounds_of_xNormF S hA)
    exact ⟨h2, h4⟩
  · have hB2 : ‖B‖ < 2 * c₂₀ * mn := by
      have : 0 < c₂₀ * mn := mul_pos hc₂₀ hmn0
      linarith only [hB, this]
    rw [((hev B (hB2.trans hrad)).iteratedFDeriv ℂ m).eq_of_nhds]
    exact hD m hm1 hm5 B hB v i₀
  · exact ward_of_invariance G hGc hG _ (nearTerm c T.E X z) (ρ₀ := 2 * c₂₀ * mn) (s := c₂₀ * mn / 32)
      (by positivity) (by positivity) (fun B hB => (hAnT B hB).1) hCx
  · -- (iv), holomorphy and the bound
    obtain ⟨h1, h2⟩ := (hIV hyp).1 B hBN hB
    have hBr : ‖B‖ < Q.P.C_d * cubeEps S Q := by
      have : 0 < Q.P.C_d * cubeEps S Q := by
        have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; unfold cubeEps; positivity
      linarith only [hB, this]
    exact ⟨h1.congr (hev B hBr).symm, by rw [nearTerm_eq c T.E X z hBr]; exact h2⟩
  · -- (iv), the derivatives
    have hBr : ‖B‖ < Q.P.C_d * cubeEps S Q := by
      have : 0 < Q.P.C_d * cubeEps S Q := by
        have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; unfold cubeEps; positivity
      linarith only [hB, this]
    rw [((hev B hBr).iteratedFDeriv ℂ m).eq_of_nhds]
    exact (hIV hyp).2 m hm1 hm5 B hBN hB v i₀

end RetainedSmallField
end CoreLean

end
