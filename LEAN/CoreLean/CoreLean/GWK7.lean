module

public import CoreLean.GWK6

@[expose] public section

/-! # `lem:g-walks`: the block bound of `K(h_□)G_□h_□` at the configurations small on `□̃⁹`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): `K(h_□)G_□h_□` has the block bound
`(b_E/M_w, 0, 7δ_sf/8)` in `□̃⁴` at every configuration small on `□̃⁹` with `α + α₁ ≤ c`, `b_E = vectorEllipticConstant`
with the curvature number `10αL`, the box number `3` and the kernel numbers at `α = 18L²c`. The frame `V` of `frame_global`
agrees with the configuration on `□̃⁵`, where the term reads it (`gwK_loc5`); at `V` the parameters of smallness are
raised to `(c − α₁, α₁)` (`SmallOn.le_params`), `gwK_single_small` gives the single-block bound, and
`HB_src1_of_single` the block bound.
* `gwKbS`, `gwK_HB_adm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The number of the block bound of `K(h_□)G_□h_□`**, for the local sequence `T` and `A = 18L²c`. -/
def gwKbS (S T : SeqDom) (N : ℕ) (KoW CW' Koₜ Cₜ C1 C2 A : ℝ) : ℝ :=
  vectorEllipticConstant S N (10 * A * S.L) 3 (7 / 8 * dsf1 T N) C1 C2 (gwKv T N KoW CW' Koₜ Cₜ A)
    (gwKg T N KoW CW' Koₜ Cₜ A) / (S.L : ℝ) ^ S.mM

/-- The six conditions on `A = 18L²c` of `gwK_single_small` from `18L⁶c ≤ μ₀` and the bounds on `μ₀`. -/
lemma gwK_param_conds {Lx c μ₀ a cQ Ko CQ : ℝ} (hL1 : 1 ≤ Lx) (hc : 0 ≤ c) (hKo : 0 ≤ Ko) (hCQ : 0 ≤ CQ)
    (hcQ : 0 < cQ) (hcμ : 18 * Lx ^ 6 * c ≤ μ₀) (hμa : μ₀ ≤ a) (hμQ : μ₀ ≤ cQ / (Ko + 1))
    (hμl : μ₀ ≤ Real.log 2 / (4 * (CQ + 1) * (Ko + 1))) (hμ5 : μ₀ ≤ 1 / 512) (hμ2 : μ₀ ≤ 1 / 20) :
    18 * Lx ^ 2 * c ≤ a ∧ 18 * Lx ^ 2 * c * Lx ≤ cQ ∧ Ko * (18 * Lx ^ 2 * c * Lx) ≤ cQ ∧
      Real.exp (4 * Lx ^ 3 * CQ * (Ko * (18 * Lx ^ 2 * c * Lx))) - 1 ≤ 1 ∧ 18 * Lx ^ 2 * c ≤ 1 / 512 ∧
      10 * (18 * Lx ^ 2 * c) * Lx ≤ 1 / 2 := by
  have hL2 : Lx ^ 2 ≤ Lx ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL3 : Lx ^ 3 ≤ Lx ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have hA6 : 18 * Lx ^ 2 * c ≤ 18 * Lx ^ 6 * c :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by norm_num)) hc
  have hAL : 18 * Lx ^ 2 * c * Lx ≤ 18 * Lx ^ 6 * c := by
    have e3 : 18 * Lx ^ 2 * c * Lx = 18 * Lx ^ 3 * c := by ring
    rw [e3]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL3 (by norm_num)) hc
  have hKo1 : (1 : ℝ) ≤ Ko + 1 := by linarith
  have hQ1 : μ₀ * (Ko + 1) ≤ cQ := (le_div_iff₀ (by linarith)).1 hμQ
  have ht := hAL.trans hcμ
  have ht0 : 0 ≤ 18 * Lx ^ 2 * c * Lx := by positivity
  refine ⟨hA6.trans (hcμ.trans hμa), ht.trans (hμQ.trans (div_le_self hcQ.le hKo1)), ?_, ?_,
    hA6.trans (hcμ.trans hμ5), ?_⟩
  · calc Ko * (18 * Lx ^ 2 * c * Lx) ≤ (Ko + 1) * (18 * Lx ^ 2 * c * Lx) :=
          mul_le_mul_of_nonneg_right (by linarith) ht0
      _ ≤ (Ko + 1) * μ₀ := mul_le_mul_of_nonneg_left ht (by linarith)
      _ = μ₀ * (Ko + 1) := mul_comm _ _
      _ ≤ cQ := hQ1
  · have hpos : 0 < 4 * (CQ + 1) * (Ko + 1) := by positivity
    have h1 : μ₀ * (4 * (CQ + 1) * (Ko + 1)) ≤ Real.log 2 := (le_div_iff₀ hpos).1 hμl
    have e1 : 4 * Lx ^ 3 * CQ * (Ko * (18 * Lx ^ 2 * c * Lx)) = 4 * CQ * Ko * (18 * Lx ^ 6 * c) := by ring
    have h4 : 0 ≤ 18 * Lx ^ 6 * c := by positivity
    have h5 : 4 * CQ * Ko ≤ 4 * (CQ + 1) * (Ko + 1) := by nlinarith
    have h3 : 4 * CQ * Ko * (18 * Lx ^ 6 * c) ≤ 4 * (CQ + 1) * (Ko + 1) * μ₀ :=
      calc 4 * CQ * Ko * (18 * Lx ^ 6 * c) ≤ 4 * (CQ + 1) * (Ko + 1) * (18 * Lx ^ 6 * c) :=
            mul_le_mul_of_nonneg_right h5 h4
        _ ≤ 4 * (CQ + 1) * (Ko + 1) * μ₀ := mul_le_mul_of_nonneg_left hcμ hpos.le
    have h2 : 4 * CQ * Ko * (18 * Lx ^ 6 * c) ≤ Real.log 2 := by linarith
    rw [e1]
    have h6 := Real.exp_le_exp.mpr h2
    rw [Real.exp_log (by norm_num)] at h6
    linarith
  · have h1 : 18 * Lx ^ 2 * c * Lx ≤ 1 / 20 := ht.trans hμ2
    linarith

/-- **The block bound of `K(h_□)G_□h_□` in `□̃⁴`** at the configurations small on `□̃⁹`. -/
theorem gwK_HB_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ KoW CW' Koₜ Cₜ C1 C2 : ℝ, 0 ≤ C2 ∧
      ∀ S : SeqDom, hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) → 12 * S.L ^ 2 ≤ S.L ^ S.mM → 3 ≤ S.mM →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {q : Cube S hM hR}
        (hq : (toDomainsDirichlet S hM hR hD).InD q)
        (U : Config N (SequenceAverages.N0 S)) {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c →
        smallCfg G q.1 (enl q 9) U α α₁ →
        HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind1 U (gwKc hme heM hD hG U q) (enl q 4)
          (gwKbS S (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ C1 C2
            (18 * (S.L : ℝ) ^ 2 * c)) 0
          (7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N) := by
  obtain ⟨m₀, hm₀, a, cQ, Ko, CQ, KoW, CW', Koₜ, Cₜ, ha, hcQ, hKo, hCQ, hK⟩ :=
    gwK_single_small G hGc hG hconn h₀ hh₀
  obtain ⟨cG, hcG, hGlob⟩ := frame_global G hGc hG hconn h₀ hh₀
  obtain ⟨C1, hC10, hC1⟩ := prof_lip
  obtain ⟨C2, hC20, hC2⟩ := prof_second
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = ((2 * h₀ + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : ℝ, μ₀ = min a (min (cQ / (Ko + 1)) (min (Real.log 2 / (4 * (CQ + 1) * (Ko + 1)))
      (min (1 / 512) (1 / 20)))) := ⟨_, rfl⟩
  have hμpos : 0 < μ₀ := by
    rw [hμ₀]
    refine lt_min ha (lt_min (by positivity) (lt_min (by positivity) (lt_min (by norm_num) (by norm_num))))
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = min cG (min (1 / 32) (μ₀ / (18 * Lr ^ 6))) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hcd]; exact lt_min hcG (lt_min (by norm_num) (by positivity))
  refine ⟨m₀, hm₀, c, hcpos, KoW, CW', Koₜ, Cₜ, C1, C2, hC20, ?_⟩
  intro S hSh hRM21 hnn hML hM3 hM hR e m' hme heM he hmm hRe ΩD hD hWD q hq U α α₁ hα hα₁ hc hU
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hL1 : (1 : ℝ) ≤ S.L := hLS ▸ hLr1
  have hcG' : α + α₁ ≤ cG := hc.trans (hcd ▸ min_le_left _ _)
  have h32 : c ≤ 1 / 32 := hcd ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hcμ : 18 * (S.L : ℝ) ^ 6 * c ≤ μ₀ := by
    have h1 : c ≤ μ₀ / (18 * Lr ^ 6) := hcd ▸ (min_le_right _ _).trans (min_le_right _ _)
    have hpos : 0 < 18 * Lr ^ 6 := by positivity
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have hμa : μ₀ ≤ a := hμ₀ ▸ min_le_left _ _
  have hμQ : μ₀ ≤ cQ / (Ko + 1) := hμ₀ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hμl : μ₀ ≤ Real.log 2 / (4 * (CQ + 1) * (Ko + 1)) :=
    hμ₀ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμ5 : μ₀ ≤ 1 / 512 :=
    hμ₀ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμ2 : μ₀ ≤ 1 / 20 :=
    hμ₀ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hca, hcQ1, hcQ2, hcQ3, hc512, hω⟩ := gwK_param_conds hL1 hcpos.le hKo hCQ hcQ hcμ hμa hμQ hμl hμ5 hμ2
  -- the frame
  obtain ⟨V, hVU, -, hVl, -, -⟩ := hGlob S hSh hRM21 hnn hM hR hme heM hD hq U hα hα₁ hcG' hU
  have hSmallU : SmallOn G S q.1 (enl q 9) U α α₁ := smallOn_of_smallCfg hU
  have hSmallV : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V α α₁ :=
    smallOn_congr (hSmallU.mono (tcube_mono S q.1 _ (by norm_num))) hVU
  have hSmallV' : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V (c - α₁) α₁ :=
    hSmallV.le_params (by linarith) le_rfl
  have hUV : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = V μ x :=
    fun μ x h1 h2 => (hVU μ x h1 h2).symm
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hpow : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
    have hL0 : (0 : ℝ) ≤ S.L := by positivity
    nlinarith
  have hsc : c - α₁ + α₁ = c := sub_add_cancel c α₁
  have hb0 : 0 ≤ gwKbS S (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ C1 C2
      (18 * (S.L : ℝ) ^ 2 * c) := by
    have hk : 0 ≤ max C1 (3 : ℝ) := le_max_of_le_right (by norm_num)
    have hv : 0 ≤ gwKv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ
        (18 * (S.L : ℝ) ^ 2 * c) := abs_nonneg _
    have hg : 0 ≤ gwKg (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ
        (18 * (S.L : ℝ) ^ 2 * c) := abs_nonneg _
    unfold gwKbS vectorEllipticConstant
    positivity
  have hHB := HB_src1_of_single V (gwKc hme heM hD hG V q) (enl q 4) hb0
    (fun J => congrArg (HL (indD S ΩD)) (gwK_rest hme heM hD hG V q J))
    (fun J => congrArg (HL (indD S ΩD)) (gwK_cut hme heM hD hG V hq J))
    (fun J μ x hx => by
      show ((indD S ΩD x : ℝ) : ℂ) • gwK hG hM hR hme heM hD V q J μ x = 0
      rw [gwK_van hme heM hD hG hML hRMS hnn V hq J μ x hx, smul_zero])
    (fun y₀ J m hm hJ hsupp μ x => by
      have h := hK S hSh hM3 hML hRMS hnn hM hR hme heM he hmm hRe hD hq V (α₀ := c - α₁) (α₁ := α₁) (by linarith)
        hα₁ (by rw [hsc]; exact h32) (by rw [hsc]; exact hca) (by rw [hsc]; exact hcQ1) (by rw [hsc]; exact hcQ2)
        (by rw [hsc]; exact hcQ3) (by rw [hsc]; exact hc512) (by rw [hsc]; exact hω) hSmallV'
        (fun μ z Z => hVl μ z Z) hC10 hC1 hC20 hC2 J y₀ hm hJ hsupp μ x
      rw [hsc] at h
      exact h)
  have hloc : gwKc hme heM hD hG U q = gwKc hme heM hD hG V q :=
    congrArg (fun T => HL (indD S ΩD) * T) (gwK_loc5 hme heM hD hG hq he hML hRMS (by omega)
      (cubeT_RM hme heM hD hq he) (cubeT_nT hme heM hD hq (hm₀.trans hmm)) U V hUV)
  rw [hloc]
  exact hHB

end WalkFamilies
end CoreLean

end
