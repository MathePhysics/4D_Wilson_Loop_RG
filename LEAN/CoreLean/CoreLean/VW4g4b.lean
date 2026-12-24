module

public import CoreLean.VW4g4a

@[expose] public section

/-! # `lem:vertex-walks` at `Ω_D = 𝕋`

BALABAN_CORE.tex, `lem:vertex-walks` (l. 10172–10249). The inputs, at the common rate
`δ = min(δ_s/2, δ_t/2, 2^{-6}δ_p)` on `𝔔^γ_v(c)`, `c` the least of the numbers of the inputs, of `1/640` and of the
number which makes the configurations of `𝔔^γ_v(□, 0)` small enough for `frame_walk_data`: the families of
`lem:scalar-walk-expansion`(ii) (`δ_s/2`), `lem:transposed-walks`(i)–(iii) (`δ_t/2`), `lem:projection-walks` (the family
of `P`, `2^{-6}δ_p`), `lem:local-units`(ii) (the family of `D^*_𝐔h²_□`, taken at the rate `4δ`), with the invertibility of
`Q'G'²Q'^*` (`scalar_block_inverse_walks_unit_T`) and the configurations of `thm:walks` (`good_config`); the walks of the
three transposed families are made equal (`congr_walks`). `vw_perS` gives (i) at the rates `δ/4 = 2^{-8}δ₀`,
`δ/8 = 2^{-9}δ₀` and (ii) at the rate `2^{-8}δ = 2^{-14}δ₀ ≥ 2^{-15}δ₀`, `δ₀ = 2^6δ`, with the constants of
`vwCvx`, which depend on `L`, `m_M` only. The thresholds of `m_w`: `L^{m_w}` above `r₁(¼, 2^{-k}δ)`,
`8 log L/(2^{-k}δ)` (`k ≤ 7`), `r₁(3/8, δ_sf)` (`frame_walk_data`), the numbers of `lem:scalar-walk-expansion`,
`lem:transposed-walks`, `M⋆` of `lem:local-units`, and `m_w ≥ 3`.
* `vwCvx`, `vertex_walks_T`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

open Classical

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds PairConcrete
open SmallFieldDecay CompressedInverse SmallFieldBlocks SequenceSymmetry BlockFormDirichlet

/-- **The constant `C_vx`** of `lem:vertex-walks`, a function of `L`, `m_M`. -/
def vwCvx (R₀ : SeqDom) (mM RW N : ℕ) (δ BD BP BG Bt : ℝ) : ℝ :=
  max 0 (max (vwCR R₀ RW N δ BD BP) (max (vwCL R₀ RW N δ BD BP BG)
    (vwgC R₀ RW (δ / 8) (vwBxL R₀ mM RW N δ BD BP BG Bt) (vwKyL R₀.L mM N (δ / 8)))))

variable {N : ℕ} [NeZero N]

/-- **`lem:vertex-walks`** (core l. 10172) at `Ω_D = 𝕋`. -/
theorem vertex_walks_T (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : VertexWalksStatementT G hG := by
  intro R₀ h28 β hβ0 hβ1 RW hRW
  have hh₀ : 1 ≤ hS R₀ := by unfold SequenceAverages.hS; omega
  have hL3 : 3 ≤ R₀.L := by omega
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast (by omega : 1 < R₀.L)
  have hL0 : (0 : ℝ) < R₀.L := by linarith
  have h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  obtain ⟨m₁, e₁, mw₁, aw₁, cw₁, Bw, Bw2, Cw, δ1, haw₁, hcw₁, -, -, -, hδ1, hSWE⟩ :=
    scalar_walk_expansion_T G hGc hG hconn R₀ h28 β hβ0 hβ1
  obtain ⟨m₂, e₂, mw₂, aw₂, cw₂, Ct, δ2, haw₂, hcw₂, -, hδ2, hTW⟩ :=
    transposed_walks_T G hGc hG hconn R₀ h28 β hβ0 hβ1
  obtain ⟨m₃, e₃, mw₃, au₃, cu₃, CP, δ3, hau₃, hcu₃, hδ3, hPW⟩ :=
    projection_walks_T G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
  obtain ⟨m₄, e₄, mw₄, aw₄, cw₄, Bsf, δsf, haw₄, hcw₄, -, -, hSBI⟩ :=
    scalar_block_inverse_walks_unit_T G hGc hG hconn R₀ h28 RW hRW
  obtain ⟨m₅, mw₅, aw₅, haw₅, hgoodS⟩ := good_config G hGc hG hconn (hS R₀) hh₀ R₀.L hL3
  obtain ⟨m₆, hm₆, a₆, ha₆, hFW⟩ := frame_walk_data (N := N) G hGc hG hconn R₀.L hL3
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (δ1 / 2) (min (δ2 / 2) (δ3 / 2 ^ 6)) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ1' : δ ≤ δ1 / 2 := hδdef ▸ min_le_left _ _
  have hδ2' : δ ≤ δ2 / 2 := hδdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hδ3' : δ ≤ δ3 / 2 ^ 6 := hδdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m₇, e₇, mw₇, Mst, ccLU, cwL, Clf, hccLU, -, -, hLU⟩ :=
    local_units hG hGc hconn R₀ h28 β hβ0 hβ1 (4 * δ) (by positivity)
  -- the constants of the domains
  obtain ⟨cF, hcFdef⟩ : ∃ c : ℝ, c = min (1 / (864 * (R₀.L : ℝ) ^ 6)) (a₆ / (486 * (R₀.L : ℝ) ^ 6)) := ⟨_, rfl⟩
  have hcF : 0 < cF := hcFdef ▸ lt_min (by positivity) (by positivity)
  obtain ⟨cc, hccdef⟩ : ∃ c : ℝ, c = min cw₁ (min cw₂ (min cu₃ (min cw₄ (min ccLU (min (1 / 640) cF))))) :=
    ⟨_, rfl⟩
  have hcc : 0 < cc := hccdef ▸ lt_min hcw₁ (lt_min hcw₂ (lt_min hcu₃ (lt_min hcw₄ (lt_min hccLU
    (lt_min (by norm_num) hcF)))))
  have hc1 : cc ≤ cw₁ := hccdef ▸ min_le_left _ _
  have hc2 : cc ≤ cw₂ := hccdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : cc ≤ cu₃ := hccdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc4 : cc ≤ cw₄ := hccdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hc5 : cc ≤ ccLU := hccdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hc6 : cc ≤ 1 / 640 := hccdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hc7 : cc ≤ cF := hccdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  obtain ⟨aw, hawdef⟩ : ∃ a : ℝ, a = min aw₁ (min aw₂ (min au₃ (min aw₄ aw₅))) := ⟨_, rfl⟩
  have haw : 0 < aw := hawdef ▸ lt_min haw₁ (lt_min haw₂ (lt_min hau₃ (lt_min haw₄ haw₅)))
  have ha1 : aw ≤ aw₁ := hawdef ▸ min_le_left _ _
  have ha2 : aw ≤ aw₂ := hawdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : aw ≤ au₃ := hawdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha4 : aw ≤ aw₄ := hawdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have ha5 : aw ≤ aw₅ := hawdef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  -- the thresholds
  obtain ⟨nC, hnC⟩ := pow_unb_R (2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (R₀.L : ℝ) + 3) ^ 4) * Cw) hL1
  obtain ⟨nT, hnT⟩ := pow_unb_R (2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (R₀.L : ℝ) + 3) ^ 4) * Ct) hL1
  obtain ⟨nM, hnM⟩ := pow_unb_R Mst hL1
  obtain ⟨nF, hnF⟩ := pow_unb_R ((R₀.toContSeq).r1 (3 / 8) (dsf0 R₀)) hL1
  choose nr hnr using fun k : Fin 8 => pow_unb_R ((R₀.toContSeq).r1 (1 / 4) (δ / 2 ^ (k : ℕ))) hL1
  choose nl hnl using fun k : Fin 8 => pow_unb_R (8 * Real.log R₀.L / (δ / 2 ^ (k : ℕ))) hL1
  refine ⟨m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + m₇, e₁ + e₂ + e₃ + e₄ + e₇,
    mw₁ + mw₂ + mw₃ + mw₄ + mw₅ + mw₇ + 3 + nC + nT + nM + nF + ∑ k, nr k + ∑ k, nl k, aw, cc, 2 ^ 6 * δ,
    haw, hcc, by positivity, ?_⟩
  intro mM
  refine ⟨vwCvx R₀ mM RW N δ Clf CP Ct (max Ct (2 * Bw2)), le_max_left _ _, ?_⟩
  intro γ hγ S hSL hmM hM hR e m' hme heM hT10 he hm he₀ hmw hRe hnn hRM hsep hD 𝔔 D good F1 E3 RDs lam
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
  have hCtS : 2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4) * Ct ≤ (S.L : ℝ) ^ S.mM := by
    have h := hnT.le.trans (hpow nT (by omega))
    rw [← hSL] at h
    exact h
  have hMst : Mst ≤ (S.L : ℝ) ^ S.mM := hnM.le.trans (hpow nM (by omega))
  have hFr0 : S.toContSeq.r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [r1_congrL hSL, dsf0_congr hSL]
    exact (hnF.le.trans (hpow nF (by omega))).trans hXRM
  have hsr : ∑ k, nr k ≤ S.mM := by omega
  have hsl : ∑ k, nl k ≤ S.mM := by omega
  have hr : ∀ k : ℕ, k ≤ 7 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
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
  have h120 : 120 ≤ S.L ^ S.mT := le_trans (Nat.mul_le_mul_left 10 hM) hT10.le
  have h16 : (16 : ℝ) ≤ ellT S.L S.mT := by
    have h : (120 : ℝ) ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast h120
    show (16 : ℝ) ≤ 2 * (S.L : ℝ) ^ S.mT
    linarith only [h]
  have hM3 : 3 ≤ S.mM := by omega
  have hL4 : 4 ≤ S.L := by omega
  have hLT : 10 < S.L ^ S.mT := lt_of_le_of_lt (by have := Nat.one_le_pow S.mM S.L S.Lpos; omega) hT10
  have hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL2 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ hL1S (by omega)
    have hL0S : (0 : ℝ) ≤ S.L := by positivity
    have hP : (0 : ℝ) ≤ (S.L : ℝ) * (S.L : ℝ) ^ S.mM := by positivity
    calc 8 * (S.L : ℝ) ^ 3 = 8 * ((S.L : ℝ) * (S.L : ℝ) ^ 2) := by ring
      _ ≤ 8 * ((S.L : ℝ) * (S.L : ℝ) ^ S.mM) := by
          have := mul_le_mul_of_nonneg_left hL2 hL0S
          linarith
      _ ≤ 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM := by linarith
      _ ≤ _ := hRM
  have hLS : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  -- the families of the factors
  obtain ⟨-, hSWEii⟩ := hSWE S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hCwS RW hD
  obtain ⟨⟨ωG, hωG, ⟨bG, hGf⟩, hGx⟩, ⟨ω2, hω2, ⟨b2, hT2f⟩, hT2x⟩, -, ω4, hω4, ⟨b4, hT4f⟩, hT4x⟩ :=
    hTW S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hCtS RW hD
  obtain rfl : ωG = supWalk hD RW := funext fun j => RWalk.ext_cubes (hωG j)
  obtain rfl : ω2 = supWalkRev hD RW := funext fun j => RWalk.ext_cubes (hω2 j)
  choose ω3 hω3 hT3 using hSWEii
  obtain ⟨⟨bP, hPf, hPx⟩, -⟩ :=
    hPW S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hsep hD
  obtain ⟨-, hMD⟩ := hSBI S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hsep hD
  obtain ⟨Cu, -, hLUS⟩ := hLU S.mM
  obtain ⟨-, hii, -⟩ := hLUS S rfl hM hR hme heM
    ⟨hSL, hT10, he, by omega, by omega, by omega, hRe, hnn, hRM, hMst⟩ h16 RW hD (Or.inl rfl)
  obtain ⟨-, ⟨bD, hDf, hDx⟩, -⟩ := hii (walkZ hD RW) (fun _ => rfl)
  -- the frames
  have hFrame : vwFrameHyp hD G cc := by
    refine vw_frame hD (hme := hme) (heM := heM) (a := a₆) ?_ ?_
      (hFW S hSL hM hR hme heM he (by omega) hRe hT10 hRM hFr0 hD)
    · have h := hc7.trans (hcFdef ▸ min_le_left _ _ : cF ≤ 1 / (864 * (R₀.L : ℝ) ^ 6))
      rw [hLS]
      have hp : 0 < 864 * (R₀.L : ℝ) ^ 6 := by positivity
      calc 864 * (R₀.L : ℝ) ^ 6 * cc ≤ 864 * (R₀.L : ℝ) ^ 6 * (1 / (864 * (R₀.L : ℝ) ^ 6)) :=
            mul_le_mul_of_nonneg_left h hp.le
        _ = 1 := by field_simp
    · have h := hc7.trans (hcFdef ▸ min_le_right _ _ : cF ≤ a₆ / (486 * (R₀.L : ℝ) ^ 6))
      rw [hLS]
      have hp : 0 < 486 * (R₀.L : ℝ) ^ 6 := by positivity
      calc 486 * (R₀.L : ℝ) ^ 6 * cc ≤ 486 * (R₀.L : ℝ) ^ 6 * (a₆ / (486 * (R₀.L : ℝ) ^ 6)) :=
            mul_le_mul_of_nonneg_left h hp.le
        _ = a₆ := by field_simp
  have sk := sourceKind_isBlockNorm (N := N) (S := S)
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have hgood : ∀ Φ, good Φ → (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified) ∧
      IsUnit (DeltaC S Φ.U) ∧ UnitMD S hG (quadData D Φ) ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧
      ∀ x, Φ.ψ x ∈ G.lieC := fun Φ hΦ => by
    obtain ⟨hUc, hWS, -, hΔ⟩ := hgoodS S hSL hSh hM hR hme heM (by omega) hT10 he (by omega) hRe hRM hnn hD Φ.U
      (walkConfig_mono ha5 hΦ.2.1)
    exact ⟨hUc, hWS, hΔ, hMD Φ ⟨admissible_sub (QvT_sub_Qw G hc4 γ β) hΦ.1, walkConfig_mono ha4 hΦ.2.1⟩,
      hΦ.2.2.1, hΦ.2.2.2⟩
  have hreset : ∀ Φ, good Φ → good Φ.reset := fun Φ hΦ =>
    ⟨fun q r hq hr hX => QvT_reset cc γ β hγ q r Φ (hΦ.1 q r hq hr hX), hΦ.2.1,
      fun μ ν x => by simp [Quad.reset], fun _ => h0⟩
  obtain ⟨hI1, hI2, hII⟩ := vw_perS hG hD hGc hconn h0 β hβ0.le hβ1.le (c := cc) (γ := γ)
    (by linarith) hγ hM3 hLT hRM3 hL4 hsep hδ hr hFrame (ωQ := walkZ hD RW) (fun _ => rfl) (good := good)
    (fun Φ hΦ => hΦ.1) hgood hreset
    ((hDf.mono (QvT_sub_Qw G hc5 γ β)).congr_params rfl rfl (by ring))
    ((hPf.mono (QvT_sub_Qw G hc3 γ β)).mono_rate sk.nonneg hδ3')
    ((hGf.mono (QvT_sub_Qw G hc2 γ β)).mono_rate sk.nonneg hδ2')
    (fun Φ hΦ => expOn_univ (field1_rest_univ β) (hDx Φ (admissible_sub (QvT_sub_Qw G hc5 γ β) hΦ.1)))
    (fun Φ hΦ => hPx Φ ⟨admissible_sub (QvT_sub_Qw G hc3 γ β) hΦ.1, walkConfig_mono ha3 hΦ.2.1⟩)
    (fun Φ hΦ => hGx Φ ⟨admissible_sub (QvT_sub_Qw G hc2 γ β) hΦ.1, walkConfig_mono ha2 hΦ.2.1⟩)
    (fun j U => scalarDirichletWalkTLinear hM hR hme heM hD U j.1.1 j.1.2) (ωT := supWalkRev hD RW)
    (((hT2f.mono (QvT_sub_Qw G hc2 γ β)).mono_rate sk.nonneg hδ2').mono_const (le_max_left Ct (2 * Bw2)))
    (fun μ => ((((hT3 μ).1.congr_walks (fun j => (hω3 μ j).trans (hω2 j).symm)).mono
      (QvT_sub_Qw G hc1 γ β)).mono_rate sk.nonneg hδ1').mono_const (le_max_right Ct (2 * Bw2)))
    ((((hT4f.congr_walks (fun j => (hω4 j).trans (hω2 j).symm)).mono (QvT_sub_Qw G hc2 γ β)).mono_rate
      dk.nonneg hδ2').mono_const (le_max_left Ct (2 * Bw2)))
    (fun Φ hΦ => hT2x Φ ⟨admissible_sub (QvT_sub_Qw G hc2 γ β) hΦ.1, walkConfig_mono ha2 hΦ.2.1⟩)
    (fun μ Φ hΦ => vw_T3_exp μ ((hT3 μ).2 Φ ⟨admissible_sub (QvT_sub_Qw G hc1 γ β) hΦ.1,
      walkConfig_mono ha1 hΦ.2.1⟩))
    (fun Φ hΦ => hT4x Φ ⟨admissible_sub (QvT_sub_Qw G hc2 γ β) hΦ.1, walkConfig_mono ha2 hΦ.2.1⟩)
  -- the constants
  have hK1 : vwCR S RW N δ Clf CP ≤ vwCvx R₀ mM RW N δ Clf CP Ct (max Ct (2 * Bw2)) := by
    rw [vwCR_congr hSL]
    exact le_max_of_le_right (le_max_left _ _)
  have hK2 : vwCL S RW N δ Clf CP Ct ≤ vwCvx R₀ mM RW N δ Clf CP Ct (max Ct (2 * Bw2)) := by
    rw [vwCL_congr hSL]
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hK3 : γ * vwgC S RW (δ / 8) (vwBx S RW N δ Clf CP Ct (max Ct (2 * Bw2))) (vwKy S N (δ / 8)) ≤
      vwCvx R₀ mM RW N δ Clf CP Ct (max Ct (2 * Bw2)) * γ := by
    rw [vwgC_congr hSL, vwBx_eqL hSL, vwKy_eqL, hSL, hmM, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hγ.le
  refine ⟨qvT_localDomains hG (hc6.trans (by norm_num)) γ β, ?_, ?_, ?_⟩
  · obtain ⟨b, h, x⟩ := hI1
    refine ⟨b, ?_, ?_⟩
    · with_reducible refine (h.mono_const hK1).congr_params rfl rfl ?_
      ring
    · with_reducible exact x
  · obtain ⟨b, h, x⟩ := hI2
    refine ⟨b, ?_, ?_⟩
    · with_reducible refine (h.mono_const hK2).congr_params rfl rfl ?_
      ring
    · with_reducible exact x
  · obtain ⟨b, hfam, hexp, hid, hJ⟩ := hII
    have hrate : 2 ^ 6 * δ / 2 ^ 15 ≤ δ / 2 ^ 8 := by
      rw [show 2 ^ 6 * δ / 2 ^ 15 = δ / 2 ^ 9 by ring]
      exact div_le_div_of_nonneg_left hδ.le (by norm_num) (by norm_num)
    refine ⟨b, ?_, ?_, ?_, ?_⟩
    · with_reducible exact (hfam.mono_const hK3).mono_rate fk1.nonneg hrate
    · intro Φ hΦ A
      convert hexp Φ hΦ A using 1
      rfl
    · exact hid
    · intro ι Φ Φ' hU hJe hc hK hK' _ _ A
      with_reducible exact hJ ι Φ Φ' hU hJe hc hK hK' A

end WalkFamilies
end CoreLean

end
