import CoreLean.LocalUnitsII
import CoreLean.WalkLocalTransports
import CoreLean.WalkLocalDomainsOpen
import CoreLean.PartitionTorus
import CoreLean.RetainedLandauDivergenceCanonical
import CoreLean.RetainedDivergenceOperatorChart
import CoreLean.RetainedDivergenceOperatorsUniform

/-! # `lem:local-units`

BALABAN_CORE.tex, l. 10025–10055. The constants are fixed by `L = R₀.L`, `G`, `β` and the rate `δ₀`:

* the chart of `prop:divergence-operators` at `L` (`retained_landau_divergence_with_global_constants_positive_uniform`,
  `retained_divergence_operator_uniform_chart`, `retained_divergence_operators_with_chart`, with `c_avg = c₆ = 1` and
  the gauge cutoff `retainedVectorSchauderGaugeCutoff N`), which gives the parameters `P` of `lem:cube-setting` and,
  at every frame of a cube, the chart data of the local sequence (`hChart` of `units_families`) with the second entry
  `0` (`zero_divergence_witness`);
* the numbers of `qgood1_small`, `Qat_small_le`, `Wf_double_small` at `h = (L - 1)/2`, and the profile constants
  (`prof_lip`, `prof_second`);
* `c_cube` below all of them and below the cutoff of `lem:cube-setting`, `c_w = c_cube` (`Qu c = Qw c` at `r = 0`);
* `m₀ = m_sf`, `M_w ≥ L³`, and `e₀` with `L^{e₀}` above the thresholds of `lem:cube-setting`;
* `C_lf` the largest of the constants of the six families of (ii) at the rate `δ₀/4`, and `C_u` the larger of `C_lf`
  and the constant of `units_families` at the block size `L^{m_M}`.

Every sequence of the setting has `L = R₀.L`; the parameters `P` are carried to it along this equality
(`param_cast`, `cubePairCutoff_cast`), and the constants which depend on the sequence through `L` only are equal
(`r1_eq`, `gbc_eq`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  ConcretePairing

variable {N : ℕ} [NeZero N]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
set_option hygiene false in
/-- The reblocked local sequence of `□` (`r = 0`). -/
local notation "TT" => cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm
set_option hygiene false in
/-- Its clipped domain. -/
local notation "ΩQ" => cubeSmallFieldDomain (S := S) hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) ΩD

omit [NeZero N] in
/-- A function of the parameters takes the same value at `P` and at `P` carried along `L = L'`. -/
lemma param_cast {α : Sort*} {L L' : ℕ} (h : L = L') (P : RetainedPropagatorCorollaryParameters L')
    (F : ∀ n, RetainedPropagatorCorollaryParameters n → α) : F L (h.symm ▸ P) = F L' P := by
  subst h
  rfl

omit [NeZero N] in
/-- The cutoff of `lem:cube-setting` depends on the sequence through `L` only. -/
lemma cubePairCutoff_cast {S T : SeqDom} (h : S.L = T.L) (P : RetainedPropagatorCorollaryParameters T.L) (N : ℕ)
    (cPair cAvg c₆ cS : ℝ) :
    retainedCubePairCutoff (S := S) (h.symm ▸ P) N cPair cAvg c₆ cS =
      retainedCubePairCutoff (S := T) P N cPair cAvg c₆ cS := by
  cases S
  dsimp only at h
  subst h
  rfl

omit [NeZero N] in
/-- The radius `r₁` depends on the sequence through `L` only. -/
lemma r1_eq {S T : SeqDom} (h : S.L = T.L) (α δ : ℝ) : S.toContSeq.r1 α δ = T.toContSeq.r1 α δ := by
  show max 1 ((16 * Real.log (S.L : ℝ) + 4) / (α * δ)) = max 1 ((16 * Real.log (T.L : ℝ) + 4) / (α * δ))
  rw [h]

omit [NeZero N] in
/-- The constant of `lem:global-bounds` depends on the sequence through `L` only. -/
lemma gbc_eq {S T : SeqDom} (h : S.L = T.L) (r B : ℝ) :
    retainedGlobalBoundConstant S r B = retainedGlobalBoundConstant T r B := by
  have e : ∀ U : SeqDom, retainedGlobalBoundConstant U r B = (1 + 2 * Real.exp r) * ((U.L : ℝ) ^ 4 * B *
      (2 ^ 21 * (U.L : ℝ) ^ 8 * Real.exp (2 * (1 / 2 * (r / 2))) * (1 / 2 * (r / 2))⁻¹ ^ 4)) := fun U => rfl
  rw [e S, e T, h]

omit [NeZero N] in
/-- The constant of `lem:global-bounds` is nonnegative for a positive rate and a nonnegative coefficient. -/
lemma gbc_nonneg (S : SeqDom) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) : 0 ≤ retainedGlobalBoundConstant S r B := by
  unfold retainedGlobalBoundConstant Summation.ContSeq.c1
  positivity

/-- The gauge cutoff of the vector Schauder estimate is positive. -/
lemma schauderGaugeCutoff_pos : 0 < retainedVectorSchauderGaugeCutoff N := by
  have hN : 0 < N := NeZero.pos N
  unfold retainedVectorSchauderGaugeCutoff
  positivity

/-- The cutoff of `lem:cube-setting` is positive. -/
lemma cubePairCutoff_pos {T : SeqDom} (P : RetainedPropagatorCorollaryParameters T.L) {cPair cAvg c₆ cS : ℝ}
    (hcPair : 0 < cPair) (hcAvg : 0 < cAvg) (hc₆ : 0 < c₆) (hcS : 0 < cS) :
    0 < retainedCubePairCutoff (S := T) P N cPair cAvg c₆ cS := by
  have hLn : 0 < T.L := T.Lpos
  have hN : 0 < N := NeZero.pos N
  have ha := P.a_sf_pos
  have hcut : 0 < P.cutoff N cAvg := by
    unfold RetainedPropagatorCorollaryParameters.cutoff retainedWalkThreshold
    positivity
  unfold retainedCubePairCutoff retainedRegularSettingCutoff
  dsimp only
  positivity

/-- **`lem:local-units`** (core l. 10025): `LocalUnitsStatement`. The constants are those listed in the header; for a
sequence of the setting, (i) is `qu_localDomains`, (ii) is `local_units_ii` at the rate `δ₀/4`, and (iii) is
`units_families` at the rate `δ₀/4` with the parameters `P` carried to the sequence, its constant being at most `C_u`
(`IsWalkFamily.mono_B`). -/
theorem local_units {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) : LocalUnitsStatement G hG := by
  intro R₀ hL28 β hβ hβ1 δ₀ hδ₀
  -- the chart of `prop:divergence-operators` at `L = R₀.L`
  obtain ⟨a, ha, hDiv⟩ :=
    retained_landau_divergence_with_global_constants_positive_uniform hG hGc hconn (L := R₀.L) R₀.three_le_L
  have hChart0 := retained_divergence_operator_uniform_chart G hGc hG hconn R₀.L R₀.L_odd R₀.three_le_L
    (cAvg := 1) one_pos ha 1 (retainedVectorSchauderGaugeCutoff N)
  obtain ⟨P₀, cPair, θ, ϱ, CQ, κ, γb, CT, CP, CR, hcPair, hθ, hr, hθr, hCQ, hκ, hγb, hCT, hcoef, hOps⟩ :=
    retained_divergence_operators_with_chart hG hGc hconn R₀ le_rfl hChart0 hDiv
  obtain ⟨cDiv, Bd, hcDiv, -, hBd1, hOpsβ⟩ := hOps β hβ hβ1
  -- the numbers of the cone conditions, the kernel bound of `Q` and the transports
  have hh : 1 ≤ hS R₀ := by unfold hS; omega
  obtain ⟨cq, hcq0, hQG⟩ := WalkLocalTransports.qgood1_small G hGc (hS R₀) hh
  obtain ⟨cQ, hcQ0, hQA⟩ := WalkLocalTransports.Qat_small_le G hGc (hS R₀) hh
  obtain ⟨cW, hcW0, hWD⟩ := WalkLocalTransports.Wf_double_small G hGc hconn (hS R₀) hh
  -- the profile constants
  obtain ⟨C1, hC10, hC1⟩ := prof_lip
  obtain ⟨C2, hC20, hC2⟩ := prof_second
  -- `e₀`: `L^{e₀}` above the thresholds of `lem:cube-setting`
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast (show 1 < R₀.L by omega)
  obtain ⟨e₀, hX⟩ := pow_unbounded_of_one_lt (max ((P₀.size.R_sf : ℝ) * (R₀.L : ℝ) ^ P₀.size.m_sf)
    (max ϱ (max (4 * (R₀.L : ℝ) ^ 2) (R₀.toContSeq.r1 (1 / 2) (θ / 2))))) hL1
  have hE₀ : ∀ e, e₀ ≤ e → max ((P₀.size.R_sf : ℝ) * (R₀.L : ℝ) ^ P₀.size.m_sf)
      (max ϱ (max (4 * (R₀.L : ℝ) ^ 2) (R₀.toContSeq.r1 (1 / 2) (θ / 2)))) ≤ (R₀.L : ℝ) ^ e :=
    fun e he => hX.le.trans (pow_le_pow_right₀ hL1.le he)
  -- `c_cube`
  have hcut0 : 0 < retainedCubePairCutoff (S := R₀) P₀ N cPair 1 1 (retainedVectorSchauderGaugeCutoff N) :=
    cubePairCutoff_pos P₀ hcPair one_pos one_pos schauderGaugeCutoff_pos
  have hLR : (0 : ℝ) < R₀.L := by linarith
  set ccube : ℝ := min (retainedCubePairCutoff (S := R₀) P₀ N cPair 1 1 (retainedVectorSchauderGaugeCutoff N))
    (min (1 / (18 * (R₀.L : ℝ))) (min (1 / 640) (min cq (min cQ (min cW (1 / 256)))))) with hccube
  have hcpos : 0 < ccube := lt_min hcut0 (lt_min (by positivity) (lt_min (by norm_num)
    (lt_min hcq0 (lt_min hcQ0 (lt_min hcW0 (by norm_num))))))
  have hccut : ccube ≤ retainedCubePairCutoff (S := R₀) P₀ N cPair 1 1 (retainedVectorSchauderGaugeCutoff N) :=
    min_le_left _ _
  have hcL : ccube ≤ 1 / (18 * (R₀.L : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hc640 : ccube ≤ 1 / 640 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc4 : ccube ≤ cq :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc5 : ccube ≤ cQ := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hc6 : ccube ≤ cW := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hc256 : ccube ≤ 1 / 256 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hc7 : ccube ≤ 1 / 4 := hc256.trans (by norm_num)
  have hc3 : 640 * ccube ≤ 1 := by linarith
  -- `C_lf`
  set Clf : ℝ := max (1 + 2 * (776 * max C1 3 * (R₀.L : ℝ) + 3))
    (max (Real.exp (δ₀ / 4 * (4 * (R₀.L : ℝ) * ((R₀.L : ℝ) + 2))) * (4 * (2 + 2 * (776 * max C1 3 * (R₀.L : ℝ) + 3))))
      (max 2 (max (Real.exp (δ₀ / 4 * (16 * (R₀.L : ℝ) + 4)) * (16 * (R₀.L : ℝ) ^ 2))
        (Real.exp (δ₀ / 4 * (16 * (R₀.L : ℝ) + 4)) * (48 * (N : ℝ)))))) with hClf
  have hClf0 : 0 ≤ Clf := le_trans (by norm_num) ((le_max_left _ _).trans ((le_max_right _ _).trans
    (le_max_right _ _)) : (2 : ℝ) ≤ Clf)
  refine ⟨P₀.size.m_sf, e₀, 3, 0, ccube, ccube, Clf, hcpos, hcpos, hClf0, ?_⟩
  intro mM
  refine ⟨max (Real.exp (δ₀ / 4 * (40 * (R₀.L : ℝ) ^ (mM + 1))) *
      max (unitCf C1 C2 R₀.L * Bd * (R₀.L : ℝ) ^ 6 * (21 + 27 * unitKh C1 R₀.L))
        (unitCv C1 C2 (252 * (N * Real.sqrt N)) 16 (retainedGlobalBoundConstant R₀ P₀.rate (P₀.coefficient N)) Bd
          R₀.L N)) Clf, le_max_right _ _, ?_⟩
  intro S hmMeq hM hR e m' hme heM hWS hT16 RW ΩD hD hWide
  subst hmMeq
  obtain ⟨hSL, h10, he, hm0, he0, hmw, -, hn, hRM21, -⟩ := hWS
  -- the inequalities of the setting
  have hLpos : 0 < S.L := S.Lpos
  have hpow : 1 ≤ S.L ^ S.mM := Nat.one_le_pow _ _ hLpos
  have h21N : 21 * S.L * S.L ^ S.mM ≤ S.R * S.L ^ S.mM := by exact_mod_cast hRM21
  have hRL21 : 21 * S.L ≤ S.R := Nat.le_of_mul_le_mul_right h21N (by positivity)
  have hRL : 16 * S.L ≤ S.R := by omega
  have hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    calc 2 * S.L ≤ 21 * S.L * 1 := by omega
      _ ≤ 21 * S.L * S.L ^ S.mM := Nat.mul_le_mul_left _ hpow
      _ ≤ S.R * S.L ^ S.mM := h21N
  have h18N : 18 * S.L ≤ S.R * S.L ^ S.mM :=
    calc 18 * S.L ≤ 21 * S.L * 1 := by omega
      _ ≤ 21 * S.L * S.L ^ S.mM := Nat.mul_le_mul_left _ hpow
      _ ≤ S.R * S.L ^ S.mM := h21N
  have hRM18 : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast h18N
  have hR1 : 1 ≤ S.R * S.L ^ S.mM := by omega
  have hLT : 10 < S.L ^ S.mT := by omega
  have hmM2 : 2 ≤ S.mM := by omega
  have hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM :=
    calc 12 * S.L ^ 2 ≤ S.L * S.L ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = S.L ^ 3 := by ring
      _ ≤ S.L ^ S.mM := Nat.pow_le_pow_right hLpos hmw
  have hδ4 : 0 ≤ δ₀ / 4 := by positivity
  have hSS : hS S = hS R₀ := by unfold hS; rw [hSL]
  have hc2 : 18 * (S.L : ℝ) * ccube ≤ 1 := by
    rw [hSL]
    calc 18 * (R₀.L : ℝ) * ccube ≤ 18 * (R₀.L : ℝ) * (1 / (18 * (R₀.L : ℝ))) :=
          mul_le_mul_of_nonneg_left hcL (by positivity)
      _ = 1 := by field_simp
  -- the parameters carried to `S`
  let PS : RetainedPropagatorCorollaryParameters S.L := hSL.symm ▸ P₀
  have hRsf : PS.size.R_sf = P₀.size.R_sf := param_cast hSL P₀ (fun _ Q => Q.size.R_sf)
  have hmsf : PS.size.m_sf = P₀.size.m_sf := param_cast hSL P₀ (fun _ Q => Q.size.m_sf)
  have hrate : PS.rate = P₀.rate := param_cast hSL P₀ (fun _ Q => Q.rate)
  have hm : PS.size.m_sf ≤ m' := hmsf.trans_le hm0
  have hc1 : ccube ≤ retainedCubePairCutoff (S := S) PS N cPair 1 1 (retainedVectorSchauderGaugeCutoff N) :=
    hccut.trans_eq (cubePairCutoff_cast hSL P₀ N cPair 1 1 (retainedVectorSchauderGaugeCutoff N)).symm
  have hRMe : max ((PS.size.R_sf : ℝ) * (S.L : ℝ) ^ PS.size.m_sf)
      (max ϱ (max (4 * (S.L : ℝ) ^ 2) (S.toContSeq.r1 (1 / 2) (θ / 2)))) ≤ (S.L : ℝ) ^ e := by
    rw [hRsf, hmsf, r1_eq hSL, hSL]
    exact hE₀ e he0
  intro 𝔔 D h h2 hbar2 a' inN lg clm
  refine ⟨⟨qu_localDomains (hM := hM) (hR := hR) hG hc256, fun q x hx => hx⟩, fun ω hω => ?_, fun ω hω => ?_⟩
  · -- (ii)
    exact local_units_ii hD RW hG (β := β) (δ := δ₀ / 4) hδ4 hn hRM18 hR1 hmM2 hC10 hC1
      (fun T hT => hQG T (hT.trans hSS)) (fun T hT => hQA T (hT.trans hSS)) (fun T hT => hWD T (hT.trans hSS))
      hc4 hc5 hc6 hc7 (Clf := Clf)
      (by
        rw [hSL]
        exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
          ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _),
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)⟩)
      ω hω
  · -- (iii)
    intro Uq Vq
    obtain ⟨hUf, hVf⟩ := units_families hme heM hD hG hGc hconn RW (β := β) (δ := δ₀ / 4) hδ4 hβ.le hβ1.le hLT hML
      hRMS hmM2 hRL he hn hWide hT16 PS cPair 1 1 (retainedVectorSchauderGaugeCutoff N) θ ϱ one_pos hm hRMe
      (δc := PS.rate) (Bg := retainedGlobalBoundConstant S PS.rate (PS.coefficient N)) (θc := θ) (Bd := Bd)
      (κ := κ) (γb := γb) (CT := CT) (γ := 0) (CQ := CQ) (rG := P₀.rate)
      (BG := retainedGlobalBoundConstant S P₀.rate (P₀.coefficient N))
      (hrate ▸ hr.le) (by linarith) hr.le (gbc_nonneg S hr hcoef)
      (hChart := fun q hq u B α₁' hu hBg => by
        obtain ⟨hCh, hOp⟩ := hOpsβ (TT) hSL _ _ _ 0 0 0 0 α₁' 0 0 le_rfl hcDiv.le hBg
          (Or.inr ⟨le_rfl, u, hu, rfl⟩) (zero_divergence_witness hG _ _ β)
        exact ⟨hOp, hCh.globalGreen, hCh.size, hCh.complex, hCh.transports, hCh.wideFine,
          (hCh.propagator β hβ hβ1).invertible⟩)
      hC10 hC1 hC20 hC2 (CΔ := 252 * (N * Real.sqrt N)) (C_Q := 16) le_rfl le_rfl
      (fun T hT => hQG T (hT.trans hSS)) (fun T hT => hQA T (hT.trans hSS)) hc1 hc2 hc3 hc4 hc5 ω hω
    have hle : Real.exp (δ₀ / 4 * (40 * (S.L : ℝ) ^ (S.mM + 1))) *
        max (unitCf C1 C2 S.L * Bd * (S.L : ℝ) ^ 6 * (21 + 27 * unitKh C1 S.L))
          (unitCv C1 C2 (252 * (N * Real.sqrt N)) 16 (retainedGlobalBoundConstant S P₀.rate (P₀.coefficient N)) Bd
            S.L N) ≤
        max (Real.exp (δ₀ / 4 * (40 * (R₀.L : ℝ) ^ (S.mM + 1))) *
          max (unitCf C1 C2 R₀.L * Bd * (R₀.L : ℝ) ^ 6 * (21 + 27 * unitKh C1 R₀.L))
            (unitCv C1 C2 (252 * (N * Real.sqrt N)) 16 (retainedGlobalBoundConstant R₀ P₀.rate (P₀.coefficient N))
              Bd R₀.L N)) Clf := by
      rw [gbc_eq hSL, hSL]
      exact le_max_left _ _
    exact ⟨⟨_, IsWalkFamily.mono_B hD hUf hle⟩, ⟨_, IsWalkFamily.mono_B hD hVf hle⟩⟩

end WalkFamilies
end CoreLean

end
