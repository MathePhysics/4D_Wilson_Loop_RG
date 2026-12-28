module

public import CoreLean.SBW65
public import CoreLean.GD29d
public import CoreLean.PW3

@[expose] public section

/-! # `lem:projection-walks` at `Ω_D = 𝕋`

BALABAN_CORE.tex, `lem:projection-walks` (l. 10062–10079). The families of `lem:scalar-walk-expansion` (`G'`),
`lem:scalar-block-inverse-walks` (`C`) and `lem:local-units`(ii) (`Q'h²`, `Q'^*h²`, `D_𝐔h²`, `D^*_𝐔h²`, taken at the rate
`4δ`, so that their rate is `δ`) are taken at the common rate `δ = min(δ₀/2, 2^{-8}δ_sf)` of `G'` and `C`, on
`𝔔_u(c_u)` with `c_u` the least of the three numbers, and at the configurations of `thm:walks` (`good_config`);
`pw_seq` gives the families of `P` and `D_𝐔PD^*_𝐔` with the constants `pwCP` and `pwCDPD`, which depend on `L` only
(`pwCP_congr`), and the rates `δ/2^4 = (4δ)/2^6` and `δ/2^6 = (4δ)/2^8`. The thresholds of `m_w`: `L^{m_w}` above the
numbers `r₁(¼, 2^{-k}δ)` and `8 log L/(2^{-k}δ)`, `k ≤ 5` (`lem:walk-expansion-product`), the number `M⋆` of
`lem:local-units`, and the number of `lem:scalar-walk-expansion`.
* `pwCP`, `pwCDPD`, `pwCP_congr`, `pwCDPD_congr`, `projection_walks_T`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities ConcretePairing

/-- The constant of the family of `P` (`pw_seq`). -/
def pwCP (T : SeqDom) (RW N : ℕ) (δ BG BC Clf : ℝ) : ℝ :=
  let c := fun k : ℕ => (T.toContSeq).c1 (1 / 4) (δ / 2 ^ k) * countN2 T.L RW
  c 3 * (T.L : ℝ) ^ 2 * (Real.sqrt N * BG) * (c 2 * (T.L : ℝ) ^ 2 * Clf * (c 1 * (T.L : ℝ) ^ 2 * BC *
    (c 0 * (T.L : ℝ) * Clf * (Real.sqrt N * BG))))

/-- The constant of the family of `D_𝐔PD^*_𝐔` (`pw_seq`). -/
def pwCDPD (T : SeqDom) (RW N : ℕ) (δ BG BC Clf : ℝ) : ℝ :=
  let c := fun k : ℕ => (T.toContSeq).c1 (1 / 4) (δ / 2 ^ k) * countN2 T.L RW
  c 5 * (T.L : ℝ) * Clf * (c 4 * pwCP T RW N δ BG BC Clf * (Real.exp (δ * (4 * T.L * (T.L + 2))) * 8))

lemma pwCP_congr {S T : SeqDom} (h : S.L = T.L) (RW N : ℕ) (δ BG BC Clf : ℝ) :
    pwCP S RW N δ BG BC Clf = pwCP T RW N δ BG BC Clf := by
  unfold pwCP
  simp only [CoreLean.SFBounds.c1_congr h, h]

lemma pwCDPD_congr {S T : SeqDom} (h : S.L = T.L) (RW N : ℕ) (δ BG BC Clf : ℝ) :
    pwCDPD S RW N δ BG BC Clf = pwCDPD T RW N δ BG BC Clf := by
  unfold pwCDPD
  rw [pwCP_congr h]
  simp only [CoreLean.SFBounds.c1_congr h, h]

variable {N : ℕ} [NeZero N]

/-- **`lem:projection-walks`** (core l. 10062) on a wide Dirichlet domain. -/
theorem projection_walks_T (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : ProjectionWalksStatementT G hG := by
  intro R₀ h28 β hβ0 hβ1 RW hRW
  have hh₀ : 1 ≤ hS R₀ := by unfold SequenceAverages.hS; omega
  have hL3 : 3 ≤ R₀.L := by omega
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast (by omega : 1 < R₀.L)
  obtain ⟨m₁, e₁, mw₁, aw₁, cw₁, Bw, Bw2, Cw, δ0, haw₁, hcw₁, -, -, -, hδ0, hSWE⟩ :=
    scalar_walk_expansion_T G hGc hG hconn R₀ h28 β hβ0 hβ1
  obtain ⟨m₂, e₂, mw₂, aw₂, cw₂, Bs, δs, haw₂, hcw₂, -, hδs, hSBI⟩ :=
    scalar_block_inverse_walks_T G hGc hG hconn R₀ h28 RW hRW
  obtain ⟨m0c, mwc, awc, hawc, hgoodS⟩ := good_config G hGc hG hconn (hS R₀) hh₀ R₀.L hL3
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (δ0 / 2) (δs / 2 ^ 8) := ⟨_, rfl⟩
  have hδ : 0 < δ := (lt_min (half_pos hδ0) (div_pos hδs (by norm_num))).trans_eq hδdef.symm
  have hδG : δ ≤ δ0 / 2 := hδdef.trans_le (min_le_left _ _)
  have hδC : δ ≤ δs / 2 ^ 8 := hδdef.trans_le (min_le_right _ _)
  obtain ⟨m₃, e₃, mw₃, Mst, ccube, cwL, Clf, hcc, -, -, hLU⟩ :=
    local_units hG hGc hconn R₀ h28 β hβ0 hβ1 (4 * δ) (mul_pos (by norm_num) hδ)
  -- the thresholds
  obtain ⟨nC, hnC⟩ := pow_unb_R (2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (R₀.L : ℝ) + 3) ^ 4) * Cw) hL1
  obtain ⟨nM, hnM⟩ := pow_unb_R Mst hL1
  choose nr hnr using fun k : Fin 6 => pow_unb_R ((R₀.toContSeq).r1 (1 / 4) (δ / 2 ^ (k : ℕ))) hL1
  choose nl hnl using fun k : Fin 6 => pow_unb_R (8 * Real.log R₀.L / (δ / 2 ^ (k : ℕ))) hL1
  obtain ⟨CPR, hCPR⟩ : ∃ C : ℝ, C = max (pwCP R₀ RW N δ (2 * Bw) (2 * Bs) Clf)
      (pwCDPD R₀ RW N δ (2 * Bw) (2 * Bs) Clf) := ⟨_, rfl⟩
  refine ⟨m₁ + m₂ + m0c + m₃, e₁ + e₂ + e₃, mw₁ + mw₂ + mwc + mw₃ + nC + nM + ∑ k, nr k + ∑ k, nl k,
    min aw₁ (min aw₂ awc), min cw₁ (min cw₂ (min ccube (1 / 4))), CPR, 4 * δ,
    (by simp only [lt_min_iff]; exact ⟨haw₁, haw₂, hawc⟩), (by simp only [lt_min_iff]; exact ⟨hcw₁, hcw₂, hcc, by norm_num⟩),
    mul_pos (by norm_num) hδ, ?_⟩
  intro S hSL hM hR e m' hme heM hT10 he hm he₀ hmw hRe hnn hRM hsep ΩD hD hW 𝔔 D a good Pop
  have hSh : hS S = hS R₀ := by unfold SequenceAverages.hS; rw [hSL]
  have hL1S : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hXRM : (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    le_trans (le_mul_of_one_le_left (by positivity) (by linarith only [hL1S])) hRM
  have hpow : ∀ n : ℕ, n ≤ S.mM → (R₀.L : ℝ) ^ n ≤ (S.L : ℝ) ^ S.mM := fun n hn => by
    rw [← hSL]; exact pow_le_pow_right₀ hL1S hn
  have hCwS : 2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4) * Cw ≤ (S.L : ℝ) ^ S.mM := by
    have h := hnC.le.trans (hpow nC (by omega))
    rw [← hSL] at h
    exact h
  have hMst : Mst ≤ (S.L : ℝ) ^ S.mM := hnM.le.trans (hpow nM (by omega))
  have hsr : ∑ k, nr k ≤ S.mM := by omega
  have hsl : ∑ k, nl k ≤ S.mM := by omega
  have hr : ∀ k : ℕ, k ≤ 5 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      8 * Real.log S.L ≤ δ / 2 ^ k * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    intro k hk
    have hnrk : nr ⟨k, by omega⟩ ≤ S.mM :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le (nr i)) (Finset.mem_univ ⟨k, by omega⟩)).trans hsr
    have hnlk : nl ⟨k, by omega⟩ ≤ S.mM :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le (nl i)) (Finset.mem_univ ⟨k, by omega⟩)).trans hsl
    refine ⟨?_, ?_⟩
    · rw [r1_congrL hSL]
      exact ((hnr ⟨k, by omega⟩).le.trans (hpow _ hnrk)).trans hXRM
    · have hpos : 0 < δ / 2 ^ k := div_pos hδ (by positivity)
      have h := ((hnl ⟨k, by omega⟩).le.trans (hpow _ hnlk)).trans hXRM
      rw [div_le_iff₀ hpos] at h
      rw [show Real.log S.L = Real.log R₀.L by rw [hSL], mul_comm (δ / 2 ^ k)]
      exact h
  -- the families of the factors
  obtain ⟨⟨ωG, hcG, hGf, hGx⟩, -⟩ :=
    hSWE S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hCwS RW hD
  obtain rfl : ωG = supWalk hD RW := funext fun j => RWalk.ext_cubes (hcG j)
  obtain ⟨bC, hC0, hxC⟩ :=
    hSBI S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hsep hD
  obtain ⟨Cu, -, hLUS⟩ := hLU S.mM
  have h120 : 120 ≤ S.L ^ S.mT := le_trans (Nat.mul_le_mul_left 10 hM) hT10.le
  have h16 : (16 : ℝ) ≤ ellT S.L S.mT := by
    have h : (120 : ℝ) ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast h120
    show (16 : ℝ) ≤ 2 * (S.L : ℝ) ^ S.mT
    linarith only [h]
  obtain ⟨-, hii, -⟩ := hLUS S rfl hM hR hme heM
    ⟨hSL, hT10, he, by omega, by omega, by omega, hRe, hnn, hRM, hMst⟩ h16 RW hD Fact.out
  obtain ⟨⟨bD, hDf, -⟩, -, ⟨bQ, hQf, -⟩, -, ⟨bQs, hQsf, -⟩, -⟩ :=
    hii (walkZ hD RW) (fun _ => rfl)
  have hc1 : min cw₁ (min cw₂ (min ccube (1 / 4))) ≤ cw₁ := min_le_left _ _
  have hc2 : min cw₁ (min cw₂ (min ccube (1 / 4))) ≤ cw₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : min cw₁ (min cw₂ (min ccube (1 / 4))) ≤ ccube :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc4 : min cw₁ (min cw₂ (min ccube (1 / 4))) ≤ 1 / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha1 : min aw₁ (min aw₂ awc) ≤ aw₁ := min_le_left _ _
  have ha2 : min aw₁ (min aw₂ awc) ≤ aw₂ := (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : min aw₁ (min aw₂ awc) ≤ awc := (min_le_right _ _).trans (min_le_right _ _)
  have hPg : ∀ Φ, good Φ → (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified) ∧
      IsUnit (ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))) := fun Φ hΦ => by
    obtain ⟨hUc, hWS, -, hΔ⟩ := hgoodS S hSL hSh hM hR hme heM (by omega) hT10 he (by omega) hRe hRM hnn hD Φ.U
      (walkConfig_mono ha3 hΦ.2)
    exact ⟨hUc, hWS, hΔ⟩
  obtain ⟨⟨b1, h1, x1⟩, b2, h2, x2⟩ :=
    pw_seq hG β hsep hδ hr good (fun Φ h => h.1) hPg hGf hc1 hδG
      (fun Φ hΦ => hGx Φ ⟨admissible_Qw_mono hc1 hΦ.1, walkConfig_mono ha1 hΦ.2⟩)
      hC0 hc2 hδC (fun Φ hΦ => hxC Φ ⟨admissible_Qw_mono hc2 hΦ.1, walkConfig_mono ha2 hΦ.2⟩) hc3 hc4
      (hDf.congr_params rfl rfl (by ring)) (hQf.congr_params rfl rfl (by ring))
      (hQsf.congr_params rfl rfl (by ring))
  refine ⟨⟨b1, (h1.mono_const ?_).congr_params rfl rfl (by ring), x1⟩,
    b2, (h2.mono_const ?_).congr_params rfl rfl (by ring), x2⟩
  · show pwCP S RW N δ (2 * Bw) (2 * Bs) Clf ≤ CPR
    rw [pwCP_congr hSL, hCPR]
    exact le_max_left _ _
  · show pwCDPD S RW N δ (2 * Bw) (2 * Bs) Clf ≤ CPR
    rw [pwCDPD_congr hSL, hCPR]
    exact le_max_right _ _

end WalkFamilies
end CoreLean

end
