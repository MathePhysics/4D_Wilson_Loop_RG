module

public import CoreLean.ClippedCubeFineOps
public import CoreLean.GU3
public import CoreLean.GWB3c
public import CoreLean.GP3

@[expose] public section

/-! # `lem:g-walks`: `𝒵^u_□` at the configurations small on `□̃⁹`, (W2), and its family

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968). At a configuration `𝐔` small on `□̃⁹` with a
block bound `(b_𝒢, 1, κ)` of `𝒢_□` (`gwG_HB_adm`): the frame `V` of `frame_global` agrees with `𝐔` on `□̃⁵`, so the
block bound of `𝒢_□` holds at `V` (`gwG_locT`); the frame of the local sequence at `V` (`clipped_cube_fine_ops_U`, rate
`δ_sf,0`) gives `local_value`; `gwZU_HB_frame` at `V` transfers to `𝐔` by `gwZU_loc`. The summation at the rate `θ/2`
is a hypothesis, as in `gwB_HB_adm`. Holomorphy: `𝒢_□` (`gwG_analyticAt`), `G'_□` (`cubeGp'_analyticAt`), `Z_□`
(`Zq_analyticAt`). Covariance: `gwG_gauge`, `cubeGp'_gauge`, `Zq_gauge`. The family follows from `one_cube_family_gen`
with the radius `2`, sources (`1`-forms) to sources.
* `gwZU_HB_adm`, `gwZU_analyticAt`, `gwZU_gauge`, `gwZU_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The block bound of `𝒵^u_□` in `□̃⁶` at the configurations small on `□̃⁹`**, from a block bound `(b_𝒢, 1, κ)` of
`𝒢_□` there and the summation at the rate `θ/2`, `θ ≤ κ`, `θ ≤ (7/8)δ_sf,0`. -/
theorem gwZU_HB_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {q : Cube S hM hR}
        (hq : (toDomainsDirichlet S hM hR hD).InD q),
        2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
          (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
              (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ) →
        (∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
          MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l) →
      ∀ (U : Config N (SequenceAverages.N0 S)) {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c →
        smallCfg G q.1 (enl q 9) U α α₁ →
      ∀ {bG κ θ c' : ℝ}, 0 ≤ bG → 0 ≤ θ → θ ≤ κ → θ ≤ 7 / 8 * dsf0 S → 0 ≤ c' →
        HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind U (gwG hG hM hR hme heM hD U q) (enl q 4) bG 1 κ →
        (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(θ / 2 * dB S y z)) ≤ c') →
        HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind U (gwZU hme heM hD hG hq U) (enl q 6)
          (zUConst S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) bG c' θ) 1 (θ / 2 / 2) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨mC, hmC, aC, KoW, CW', haC, hcube⟩ := clipped_cube_fine_ops_U G hGc hG (NeZero.pos N) hconn (2 * h₀ + 1) hL3
  obtain ⟨cG, hcG, hGlob⟩ := frame_global G hGc hG hconn h₀ hh₀
  set Lr : ℝ := ((2 * h₀ + 1 : ℕ) : ℝ) with hLr
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  refine ⟨mC, hmC, min cG (min (1 / 32) (aC / (18 * Lr ^ 2))),
    lt_min hcG (lt_min (by norm_num) (by positivity)), ?_⟩
  intro S hSh hM3 hRM hnn hM hR e m' hme heM he hm hRe ΩD hD hWD q hq hRMT hnT U α α₁ hα hα₁ hc hU bG κ θ c' hbG hθ hθκ
    hθδ hc' hGB hsum
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hcG' : α + α₁ ≤ cG := hc.trans (min_le_left _ _)
  have h32 : α + α₁ ≤ 1 / 32 := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haC' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aC := by
    have h1 : α + α₁ ≤ aC / (18 * Lr ^ 2) := hc.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpos : 0 < 18 * Lr ^ 2 := by positivity
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hR1 : 1 ≤ S.R := by have := S.Lpos; omega
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
    nlinarith
  have hSmallU : SmallOn G S q.1 (enl q 9) U α α₁ := smallOn_of_smallCfg hU
  obtain ⟨V, hVU, -, hVb, hWS, hWT⟩ := hGlob S hSh hRM hnn hM hR hme heM hD hq U hα hα₁ hcG' hU
  have hSmallV : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V α α₁ :=
    smallOn_congr (hSmallU.mono (tcube_mono S q.1 _ (by norm_num))) hVU
  obtain ⟨B, u, huG, -, -, -, hGp, H, -⟩ := hcube S hM hR hme heM hD Fact.out hq
    he hSL hm hRe' V α α₁ hα hα₁ h32 haC' hSmallV
  have hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  have hUV : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = V μ x :=
    fun μ x h1 h2 => (hVU μ x h1 h2).symm
  -- the block bound of `𝒢_□` at `V`
  have hGBV : HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind V (gwG hG hM hR hme heM hD V q) (enl q 4)
      bG 1 κ := by
    rw [← gwG_locT hme heM hD hG hq he hRMT hnT U V hUV]
    exact hGB
  have hHB := gwZU_HB_frame hme heM hD (by omega) hM3 hG hq V hVb (fun y hy x Z => (hWS y hy x).2 Z)
    (fun y hy x Z => (hWT y hy x).2 Z) hRM2 hR1 B u hu (δ := dsf0 S) H hGp hbG hθ hθκ hθδ hc' hGBV hsum
  rw [Cv_cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM] at hHB
  rw [gwZU_loc hme heM hD hG hq he hnn hRMT hnT U V hUV]
  exact hHB

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mv" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

/-- **`𝒵^u_□` is analytic along the moves.** -/
theorem gwZU_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (v : Mv) (hGw : GwIn hme heM hD hG hq (Quad.move U v).U)
    (hK : IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (Quad.move U v).U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v).U))))
    (J : Forms) :
    AnalyticAt ℂ (fun v' => gwZU hme heM hD hG hq (Quad.move U v').U J) v := by
  obtain ⟨hQG, hKF, hKM, hKG⟩ := hGw
  have hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM := hm2
  have hG' : AnalyticAt ℂ (fun v' => eclm (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
      (Quad.move U v').U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U)
      (scalarCubeDir (S := S) hM hR hme heM hD q))) v :=
    eclm_analyticAt (cubeGp'_analyticAt hme heM hD hq he hmM U v hQG hK)
  have hw := clm_apply_analyticAt hG' (gwG_analyticAt hme heM hD hG hq he hm2 U v hQG hKF hKM hKG J)
  simp only [gwZU_apply hme heM hD hG hq]
  exact Zq_analyticAt hme heM hD hq he hmM hnn U v hQG _ hw
    (fun v' x hx => Gp'_supp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) _
      (scalarCubeDir (S := S) hM hR hme heM hD q) _ (fun h => hx (scalarCubeDir_subset_cube hM hR hme heM hD hq h)))

/-- **`𝒵^u_□` is covariant** under the cone conditions near `□` at both configurations and the covariance of the
vector local inverse. -/
lemma gwZU_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u))
    (hGcov : ∀ A : Forms, vectorCubeGreen hM hR hme heM hD hG (U.gauge u) q (AdF1 u A) =
      AdF1 u (vectorCubeGreen hM hR hme heM hD hG U q A))
    (J : Forms) :
    gwZU hme heM hD hG hq (U.gauge u) (AdF1 u J) = AdF0 u (gwZU hme heM hD hG hq U J) := by
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => le_trans (by omega) (hnn l)
  have hG0 := gwG_gauge hme heM hD hG q U u hGcov J
  have hG1 := cubeGp'_gauge hme heM hD hq he hmM U u hQU hQV (gwG hG hM hR hme heM hD U q J)
  rw [gwZU_apply hme heM hD hG hq, gwZU_apply hme heM hD hG hq, hG0]
  exact (congrArg (Zq hM hR (inD_of_inDdir S hM hR hD hq) hme heM (U.gauge u)) hG1).trans
    (Zq_gauge hme heM hD hq he hmM hn2 U u hQU hQV _
      (fun x hx => Gp'_supp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U
        (scalarCubeDir (S := S) hM hR hme heM hD q) _ (fun h => hx (scalarCubeDir_subset_cube hM hR hme heM hD hq h))))

open scoped Classical in
/-- **The family of `𝒵^u_□`** with the radius `2`, sources (`1`-forms) → sources. -/
theorem gwZU_family (G : GaugeGroup N) (hG : G.LieInput) (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM)
    (RW : ℕ) (hRW : 2 ≤ RW) {cw c b θ : ℝ} (hcw : cw ≤ c) (hb : 0 ≤ b) (hθ : 0 < θ)
    (hIn : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → CubeIn hme heM hD hG hq U)
    (hInG : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → GwIn hme heM hD hG hq U)
    (hHB : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind U (gwZU hme heM hD hG hq U) (enl q 6) b 1 θ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, 2)]) ∧
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) b 1 θ ω
        (fun _ => b) (fun q => oneCubeG hD (fun q hq U => gwZU hme heM hD hG hq U) q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeG hD (fun q hq U => gwZU hme heM hD hG hq U) q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
            oneCubeG hD (fun q hq U => gwZU hme heM hD hG hq U) q Φ) := by
  have hn1 : ∀ U (f : Forms) y, 0 ≤ (sourceKind1 (N := N) (S := S)).blk U f y :=
    fun U f y => (sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U f y
  refine one_cube_family_gen G 2 hRW sourceKind1 sourceKind cw b 1 θ hb hθ hn1
    (hb_zero _ _ source_zero hn1 hb 1 θ) (fun u => funext fun x => by simp [sourceKind, Ad]) _ ?_ ?_ ?_ ?_
  · intro q hq U U' hUU
    exact gwZU_loc hme heM hD hG hq he hnn (cubeT_RM hme heM hD hq he) (cubeT_nT hme heM hD hq hm2) U U' hUU
  · intro q hq U v hΦ f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact gwZU_analyticAt hme heM hD hG hq he hm2 hnn U v (hInG q hq _ α α₁ hα hα₁ hc hs)
      (hIn q hq _ α α₁ hα hα₁ hc hs).2.2.2 f
  · intro q hq Φ u hu hΦ hΦ' f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨β, β₁, hβ, hβ₁, hc', hs'⟩ := qsmall_le hcw hΦ'
    have hcov := (cube_cov_inputs hme heM hD hG hq (le_refl m') he hML hRM hmM Φ.U u hu
      (hInG q hq _ α α₁ hα hα₁ hc hs).1 (hInG q hq _ β β₁ hβ hβ₁ hc' hs').1).1
    exact gwZU_gauge hme heM hD hG hq he (cubeT_mM hme heM hD hq hm2) hnn Φ.U u
      (hIn q hq _ α α₁ hα hα₁ hc hs).1 (hIn q hq _ β β₁ hβ hβ₁ hc' hs').1 hcov f
  · intro q hq Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact hHB q hq Φ.U α α₁ hα hα₁ hc hs

end WalkFamilies
end CoreLean

end
