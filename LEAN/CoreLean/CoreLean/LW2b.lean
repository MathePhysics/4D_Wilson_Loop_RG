module

public import CoreLean.VW4g4b
public import CoreLean.LW2a

@[expose] public section

/-! # `lem:landau-walks` at `Ω_D = 𝕋`

BALABAN_CORE.tex, `lem:landau-walks` (l. 10221–10236). The inputs, on `𝔔^γ_v(c)` with `c` the least of the numbers of
`thm:walk-structure`, `lem:divergence-walks`, `lem:vertex-walks` (`QvT_mono`, `QvT_sub_Qw`), at the common rate
`δ₀ = min(2^{-15}δ_sf, δ_d, δ_v)`: the family of `G` (`walk_structure_T`, `(2B_w, 1, 2^{-17}δ_sf)`), of `s ↦ Gf_s`
(`divergence_walks_T`, `(C_G, 1, 2^{-10}δ_d)`), of `A ↦ 𝔰_A` (`vertex_walks_T`(ii), `(C_vxγ, -1, 2^{-15}δ_v)`, with
the continuous linear map `vwSAop` of `𝔰`), and the invertibility of the compression of `Δ_𝖺` at the configurations of
`thm:walks` (`vector_unit_at_config`). `lw_T_S` gives the families; the constants: `K_θ = c₁(2^{-15}δ₀)LN''C_GC_vx`,
`B = max(2B_w, C_G)`, `K_π = 2c₁(2^{-17}δ₀)LN''K_θB`, `C_π = B + c₁(¼, 2^{-17}δ₀)LB/c₁(½, 2^{-17}δ₀)` (under the
condition on `γ`, `θ_π ≤ c₁(¼, ·)LB/c₁(½, ·)`), functions of `L`, `m_M`. The thresholds of `m_w`: `L^{m_w}` above
`r₁(¼, 2^{-k}δ₀)`, `r₁(½, 2^{-k}δ₀)`, `4 log L/(2^{-k}δ₀)` for `k ≤ 18`.
* `QvT_mono`, `vwCommL`, `vwSAop`, `lw_theta_pi_le`, `landau_walks_T`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

open Classical

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity CompressedInverse SFBounds

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Ops

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "F0" => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

omit [NeZero N] in
/-- **`𝔔^γ_v` is increasing in `c`.** -/
lemma QvT_mono (G : GaugeGroup N) {c c' : ℝ} (h : c ≤ c') (γ β : ℝ) (q : Cube S hM hR) (r : ℕ) :
    QvT (hM := hM) (hR := hR) (N := N) G c γ β q r ⊆ QvT (hM := hM) (hR := hR) (N := N) G c' γ β q r := by
  unfold QvT
  split_ifs
  · rintro Φ ⟨⟨α, α₁, hα, hα₁, hlt, hsm⟩, hv⟩
    exact ⟨⟨α, α₁, hα, hα₁, hlt.trans_le h, hsm⟩, hv⟩
  · exact subset_rfl

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- `A ↦ i[K, λ_A]`. -/
def vwCommL (D : Set (Site (SequenceAverages.N0 S))) (Φ : Quad S N) : F1 →ₗ[ℂ] Form2 N (SequenceAverages.N0 S) where
  toFun A := fun μ ν x => Complex.I • (Φ.K μ ν x * lamD hG D Φ A x - lamD hG D Φ A x * Φ.K μ ν x)
  map_add' A B := by
    funext μ ν x
    simp only [map_add, Pi.add_apply, mul_add, add_mul]
    rw [← smul_add]
    congr 1
    abel
  map_smul' c A := by
    funext μ ν x
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
    rw [← smul_sub, smul_comm]

/-- **`A ↦ 𝔰_A = (i[K, λ_A], ψ_s, ½m̃)`** as a continuous linear map. -/
def vwSAop (D : Set (Site (SequenceAverages.N0 S))) (Φ : Quad S N) (ψs : F1 →L[ℂ] F0) (mt : F1 →L[ℂ] F1) :
    F1 →L[ℂ] E3 :=
  (LinearMap.toContinuousLinearMap (vwCommL hG D Φ)).prod (ψs.prod ((1 / 2 : ℂ) • mt))

end Ops

/-- Under the condition on `θ_γ`, `θ_π ≤ c₁(¼, ·)LB/c₁(½, ·)`. -/
lemma lw_theta_pi_le {c4 c2 L n θ B : ℝ} (hc4 : 0 ≤ c4) (hc2 : 0 < c2) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hθ : c2 * n * θ ≤ 1 / 2) : 2 * c4 * L * n * θ * B ≤ c4 * L * B / c2 := by
  rw [le_div_iff₀ hc2]
  have h := mul_le_mul_of_nonneg_left hθ (show 0 ≤ 2 * c4 * L * B by positivity)
  nlinarith [h]

/-- **`lem:landau-walks`** (core l. 10221) at `Ω_D = 𝕋`. -/
theorem landau_walks_T (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : LandauWalksStatementT G hG := by
  intro R₀ h28 β hβ0 hβ1 RW hRW
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast (by omega : 1 < R₀.L)
  have hL0 : (0 : ℝ) ≤ R₀.L := by linarith
  obtain ⟨m₁, e₁, mw₁, aw₁, cw₁, Bsf, Bw, δsf, haw₁, hcw₁, hBsf, hBsfBw, hδsf, hWS⟩ :=
    walk_structure_T G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
  obtain ⟨m₂, e₂, mw₂, au₂, cu₂, δd, hau₂, hcu₂, hδd, hDW⟩ :=
    divergence_walks_T G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
  obtain ⟨m₃, e₃, mw₃, aw₃, cc₃, δv, haw₃, hcc₃, hδv, hVW⟩ :=
    vertex_walks_T G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
  obtain ⟨m₄, e₄, mw₄, -, -, aw₄, haw₄, hVU⟩ := vector_unit_at_config R₀ G hGc hG hconn
  obtain ⟨δ₀, hδdef⟩ : ∃ δ : ℝ, δ = min (δsf / 2 ^ 15) (min δd δv) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ₀ := hδdef ▸ lt_min (by positivity) (lt_min hδd hδv)
  have hδ1 : δ₀ ≤ δsf / 2 ^ 15 := hδdef ▸ min_le_left _ _
  have hδ2 : δ₀ ≤ δd := hδdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ₀ ≤ δv := hδdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨cc, hccdef⟩ : ∃ c : ℝ, c = min cw₁ (min cu₂ cc₃) := ⟨_, rfl⟩
  have hcc : 0 < cc := hccdef ▸ lt_min hcw₁ (lt_min hcu₂ hcc₃)
  have hc1 : cc ≤ cw₁ := hccdef ▸ min_le_left _ _
  have hc2 : cc ≤ cu₂ := hccdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : cc ≤ cc₃ := hccdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨aw, hawdef⟩ : ∃ a : ℝ, a = min aw₁ (min au₂ (min aw₃ aw₄)) := ⟨_, rfl⟩
  have haw : 0 < aw := hawdef ▸ lt_min haw₁ (lt_min hau₂ (lt_min haw₃ haw₄))
  have ha1 : aw ≤ aw₁ := hawdef ▸ min_le_left _ _
  have ha2 : aw ≤ au₂ := hawdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : aw ≤ aw₃ := hawdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha4 : aw ≤ aw₄ := hawdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the thresholds
  choose nr hnr using fun k : Fin 19 => pow_unb_R ((R₀.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ (k : ℕ))) hL1
  choose nr' hnr' using fun k : Fin 19 => pow_unb_R ((R₀.toContSeq).r1 (1 / 2) (δ₀ / 2 ^ (k : ℕ))) hL1
  choose nl hnl using fun k : Fin 19 => pow_unb_R (4 * Real.log R₀.L / (δ₀ / 2 ^ (k : ℕ))) hL1
  refine ⟨m₁ + m₂ + m₃ + m₄, e₁ + e₂ + e₃ + e₄, mw₁ + mw₂ + mw₃ + mw₄ + ∑ k, nr k + ∑ k, nr' k + ∑ k, nl k,
    aw, cc, δ₀, haw, hcc, hδ₀, ?_⟩
  intro mM
  obtain ⟨CG, hDWS⟩ := hDW mM
  obtain ⟨Cvx, hCvx, hVWS⟩ := hVW mM
  obtain ⟨c4, hc4def⟩ : ∃ x : ℝ, x = (R₀.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 17) := ⟨_, rfl⟩
  obtain ⟨c2, hc2def⟩ : ∃ x : ℝ, x = (R₀.toContSeq).c1 (1 / 2) (δ₀ / 2 ^ 17) := ⟨_, rfl⟩
  have hc4p : 0 < c4 := hc4def ▸ c1_pos R₀ (by norm_num) (by positivity)
  have hc2p : 0 < c2 := hc2def ▸ c1_pos R₀ (by norm_num) (by positivity)
  have hc15 : 0 < (R₀.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 15) := c1_pos R₀ (by norm_num) (by positivity)
  have hN2 : 0 ≤ countN2 R₀.L RW := by unfold countN2; positivity
  obtain ⟨CG', hCG'⟩ : ∃ x : ℝ, x = max CG 0 := ⟨_, rfl⟩
  have hCG0 : 0 ≤ CG' := hCG' ▸ le_max_right _ _
  have hCGle : CG ≤ CG' := hCG' ▸ le_max_left _ _
  obtain ⟨B, hBdef⟩ : ∃ x : ℝ, x = max (2 * Bw) CG' := ⟨_, rfl⟩
  have hB : 0 ≤ B := hBdef ▸ le_max_of_le_right hCG0
  have hBw : 2 * Bw ≤ B := hBdef ▸ le_max_left _ _
  have hCG : CG' ≤ B := hBdef ▸ le_max_right _ _
  obtain ⟨Kθ, hKθ⟩ : ∃ x : ℝ, x = (R₀.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 15) * R₀.L * countN2 R₀.L RW * CG' * Cvx :=
    ⟨_, rfl⟩
  have hKθ0 : 0 ≤ Kθ := by rw [hKθ]; positivity
  refine ⟨Kθ, 2 * c4 * R₀.L * countN2 R₀.L RW * Kθ * B, B + c4 * R₀.L * B / c2, hKθ0, by positivity,
    by positivity, ?_⟩
  intro γ hγ hθ S hSL hmM hM hR e m' hme heM hT10 he hm he₀ hmw hRe hnn hRM hsep ΩD hD _ 𝔔 D good F1 E3 Gv
  have hL1S : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hXRM : (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    le_trans (le_mul_of_one_le_left (by positivity) (by linarith only [hL1S])) hRM
  have hpow : ∀ n : ℕ, n ≤ S.mM → (R₀.L : ℝ) ^ n ≤ (S.L : ℝ) ^ S.mM := fun n hn => by
    rw [← hSL]; exact pow_le_pow_right₀ hL1S hn
  have hsr : ∑ k, nr k ≤ S.mM := by omega
  have hsr' : ∑ k, nr' k ≤ S.mM := by omega
  have hsl : ∑ k, nl k ≤ S.mM := by omega
  have hr : ∀ k : ℕ, k ≤ 18 → (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      (S.toContSeq).r1 (1 / 2) (δ₀ / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      4 * Real.log S.L ≤ δ₀ / 2 ^ k * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    intro k hk
    have h1 : nr ⟨k, by omega⟩ ≤ S.mM :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le (nr i)) (Finset.mem_univ ⟨k, by omega⟩)).trans hsr
    have h2 : nr' ⟨k, by omega⟩ ≤ S.mM :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le (nr' i)) (Finset.mem_univ ⟨k, by omega⟩)).trans hsr'
    have h3 : nl ⟨k, by omega⟩ ≤ S.mM :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le (nl i)) (Finset.mem_univ ⟨k, by omega⟩)).trans hsl
    refine ⟨?_, ?_, ?_⟩
    · rw [r1_congrL hSL]
      exact ((hnr ⟨k, by omega⟩).le.trans (hpow _ h1)).trans hXRM
    · rw [r1_congrL hSL]
      exact ((hnr' ⟨k, by omega⟩).le.trans (hpow _ h2)).trans hXRM
    · have hpos : 0 < δ₀ / 2 ^ k := div_pos hδ₀ (by positivity)
      have h := ((hnl ⟨k, by omega⟩).le.trans (hpow _ h3)).trans hXRM
      rw [div_le_iff₀ hpos] at h
      rw [show Real.log S.L = Real.log R₀.L by rw [hSL], mul_comm (δ₀ / 2 ^ k)]
      exact h
  have hLS : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have h28S : 28 ≤ S.L := hSL ▸ h28
  -- the inputs
  obtain ⟨-, -, -, bW, hWf, hWx⟩ :=
    hWS S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hsep hD
  obtain ⟨bW', hW'f, hW'x⟩ :=
    hDWS S hSL hmM hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hsep hD
  obtain ⟨-, -, -, bV, hVf, hVx, hVid, -⟩ :=
    hVWS γ hγ S hSL hmM hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hsep hD
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have hgV : ∀ Φ, good Φ → Admissible hD RW (QvT (hM := hM) (hR := hR) (N := N) G cc₃ γ β) Set.univ Φ ∧
      WalkConfig G S ΩD aw₃ Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC := fun Φ hΦ =>
    ⟨admissible_sub (QvT_mono G hc3 γ β) hΦ.1, walkConfig_mono ha3 hΦ.2.1, hΦ.2.2.1, hΦ.2.2.2⟩
  obtain ⟨hI, hII, hII', hII'', hIII⟩ := lw_T_S (G := G) (𝔔 := 𝔔) (good := good) hG h28S hsep β hδ₀ hr D
    (fun Φ hΦ => hΦ.1)
    (fun Φ hΦ => (hVU S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hD Φ.U
      (walkConfig_mono ha4 hΦ.2.1)).2)
    ((hWf.mono (QvT_sub_Qw G hc1 γ β)).mono_rate sk1.nonneg (by linarith))
    (((hW'f.mono (QvT_sub_Qw G hc2 γ β)).mono_rate dk.nonneg
      (div_le_div_of_nonneg_right hδ2 (by positivity))).mono_const hCGle)
    ((hVf.mono (QvT_mono G hc3 γ β)).mono_rate fk1.nonneg (div_le_div_of_nonneg_right hδ3 (by positivity)))
    (fun Φ hΦ => hWx Φ ⟨admissible_sub (QvT_sub_Qw G hc1 γ β) hΦ.1, walkConfig_mono ha1 hΦ.2.1⟩)
    (fun Φ hΦ => hW'x Φ ⟨admissible_sub (QvT_sub_Qw G hc2 γ β) hΦ.1, walkConfig_mono ha2 hΦ.2.1⟩)
    (fun Φ hΦ => ⟨vwSAop hG D Φ (vwPsi hG hD Φ) (vwMt hG hD Φ), fun A => hVx Φ (hgV Φ hΦ) A, fun A => hVid Φ (hgV Φ hΦ) A⟩)
    (by
      rw [CoreLean.SFBounds.c1_congr hSL, CoreLean.SFBounds.c1_congr hSL, hLS, hSL]
      calc _ = c2 * countN2 R₀.L RW * (Kθ * γ) := by rw [hc2def, hKθ]
        _ ≤ 1 / 2 := by rw [hc2def]; exact hθ)
  -- the constants
  have hθγ : (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 15) * S.L * countN2 S.L RW * CG' * Cvx * γ = Kθ * γ := by
    rw [CoreLean.SFBounds.c1_congr hSL, hLS, hSL, hKθ]
  have hθ' : c2 * countN2 R₀.L RW * (Kθ * γ) ≤ 1 / 2 := by rw [hc2def]; exact hθ
  have hKγ : 0 ≤ Kθ * γ := mul_nonneg hKθ0 hγ.le
  have hBw0 : 0 ≤ 2 * Bw := by linarith
  have hN2S : countN2 S.L RW = countN2 R₀.L RW := by rw [hSL]
  refine ⟨?_, ?_, ?_, ?_, hIII⟩
  · obtain ⟨b, h, x⟩ := hI
    exact ⟨b, h.congr_params hθγ rfl rfl, x⟩
  · obtain ⟨b, h, x⟩ := hII
    refine ⟨b, h.mono_const ?_, x⟩
    rw [hθγ, CoreLean.SFBounds.c1_congr hSL, hLS, hN2S]
    have := lw_theta_pi_le hc4p.le hc2p hL0 hBw0 hθ'
    have h2 : c4 * R₀.L * (2 * Bw) / c2 ≤ c4 * R₀.L * B / c2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBw (by positivity)) hc2p.le
    rw [← hc4def]
    linarith
  · obtain ⟨b, h, x⟩ := hII'
    refine ⟨b, h.mono_const ?_, x⟩
    rw [hθγ, CoreLean.SFBounds.c1_congr hSL, hLS, hN2S, ← hc4def]
    calc 2 * c4 * R₀.L * countN2 R₀.L RW * (Kθ * γ) * (2 * Bw) ≤
        2 * c4 * R₀.L * countN2 R₀.L RW * (Kθ * γ) * B :=
          mul_le_mul_of_nonneg_left hBw (by positivity)
      _ = 2 * c4 * R₀.L * countN2 R₀.L RW * Kθ * B * γ := by ring
  · obtain ⟨b, h, x⟩ := hII''
    refine ⟨b, h.mono_const ?_, x⟩
    rw [hθγ, CoreLean.SFBounds.c1_congr hSL, hLS, hN2S]
    have := lw_theta_pi_le hc4p.le hc2p hL0 hCG0 hθ'
    have h2 : c4 * R₀.L * CG' / c2 ≤ c4 * R₀.L * B / c2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCG (by positivity)) hc2p.le
    rw [← hc4def]
    linarith

end WalkFamilies
end CoreLean

end
