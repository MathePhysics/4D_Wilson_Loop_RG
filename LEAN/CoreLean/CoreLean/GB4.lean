module

public import CoreLean.GB3

@[expose] public section

/-! # `lem:g-walks`: `ℬ_{□,κ}` at the configurations small on `□̃⁹`, and its family

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968). At a configuration small on `□̃⁹` the frame `V` of
`frame_global` agrees with it on `□̃⁵` and has links in `G^c` and transports at most doubling the norms; at `V` the frame
of the local sequence (`cube_fine_ops_U`) and the kernel bound of `C_□` at the rate `θ_C ≤ (7/8)δ_sf,0`
(`clipped_cube_block_kernel`, `thetaC_le_dsf0`) give the inputs of `gwB_HB_frame` with `δ_c = θ_C`; the summation of
`e^{-(θ_C/4)d}` and `4 log L/(R L^{M}) ≤ θ_C/4` are hypotheses. `C_g` is increasing in its last argument, so the constant
is the one at `α₁ = a`. The family follows from `one_cube_family` with the radius `2`, sources to sources.
* `gwBConst_mono`, `gwB_HB_adm`, `gwB_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
lemma gwBConst_mono (S : SeqDom) {c bA bA' Kc : ℝ} (hc : 0 ≤ c) (hKc : 0 ≤ Kc) (hb : bA ≤ bA') :
    gwBConst (N := N) S c bA Kc ≤ gwBConst (N := N) S c bA' Kc := by
  unfold gwBConst
  have ha0 := (SequenceAverages.a0_pos S).le
  have h1 : 0 ≤ c * (S.L : ℝ) ^ 4 := by positivity
  have h2 : 0 ≤ SequenceAverages.a0 S * (Real.sqrt N * Kc * 2) := by positivity
  have h3 : 0 ≤ SequenceAverages.a0 S ^ 3 := by positivity
  have := mul_le_mul_of_nonneg_right hb h2
  calc c * (S.L : ℝ) ^ 4 * (bA * SequenceAverages.a0 S * (Real.sqrt N * Kc * 2)) * SequenceAverages.a0 S ^ 3
      = c * (S.L : ℝ) ^ 4 * (bA * (SequenceAverages.a0 S * (Real.sqrt N * Kc * 2))) * SequenceAverages.a0 S ^ 3 := by
        ring
    _ ≤ c * (S.L : ℝ) ^ 4 * (bA' * (SequenceAverages.a0 S * (Real.sqrt N * Kc * 2))) * SequenceAverages.a0 S ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h1) h3
    _ = _ := by ring

/-- **The block bound of `ℬ_{□,κ}` in `□̃⁶` at the configurations small on `□̃⁹`**, with numbers depending on `G`, `N`
and `h₀ = (L − 1)/2` only, given the summation constant `c` and the spacing condition. -/
theorem gwB_HB_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (κ : Fin 4) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c₀ a : ℝ, 0 < c₀ ∧ 0 ≤ a ∧ ∀ S : SeqDom, hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ {c : ℝ}, (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * thetaC S N / 2 * dB S y z)) ≤ c) →
      4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * thetaC S N / 2 →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {q : Cube S hM hR}
        (hq : (toDomainsDirichlet S hM hR hD).InD q),
        2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
          (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
              (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ) →
        (∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
          MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l) →
      ∀ (U : Config N (SequenceAverages.N0 S)) {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c₀ →
        smallCfg G q.1 (enl q 9) U α α₁ →
        HasBlockBound (sourceKind (N := N) (S := S)) sourceKind U (gwB hme heM hD hG κ U hq) (enl q 6)
          (gwBConst (N := N) S c (gwAConst (N := N) S (Real.sqrt N * Cg (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (dsf0 S) (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
            (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) a) (dsf0 S)) (KcC S N))
          (-3) (thetaC S N / 2) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨mK, hmK, aK, haK, hKer⟩ := clipped_cube_block_kernel G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨mC, hmC, aC, KoW, CW', haC, hcube⟩ := cube_fine_ops_U G hGc hG (NeZero.pos N) hconn (2 * h₀ + 1) hL3
  obtain ⟨cG, hcG, hGlob⟩ := frame_global G hGc hG hconn h₀ hh₀
  set Lr : ℝ := ((2 * h₀ + 1 : ℕ) : ℝ) with hLr
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  refine ⟨max mK mC, le_trans hmK (le_max_left _ _),
    min cG (min (1 / 32) (min (aK / (18 * Lr ^ 2)) (aC / (18 * Lr ^ 2)))), aC,
    lt_min hcG (lt_min (by norm_num) (lt_min (by positivity) (by positivity))), haC.le, ?_⟩
  intro S hSh hRM hnn c hsum hεp hM hR e m' hme heM he hm hRe hD q hq hRMT hnT U α α₁ hα hα₁ hc hU
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hcG' : α + α₁ ≤ cG := hc.trans (min_le_left _ _)
  have h32 : α + α₁ ≤ 1 / 32 := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hpos : 0 < 18 * Lr ^ 2 := by positivity
  have haK' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aK := by
    have h1 : α + α₁ ≤ aK / (18 * Lr ^ 2) :=
      hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have haC' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aC := by
    have h1 : α + α₁ ≤ aC / (18 * Lr ^ 2) :=
      hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hSmallU : SmallOn G S q.1 (enl q 9) U α α₁ := smallOn_of_smallCfg hU
  obtain ⟨V, hVU, hVc, -, hWSf, -⟩ := hGlob S hSh hRM hnn hM hR hme heM hD hq U hα hα₁ hcG' hU
  have hSmallV : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V α α₁ :=
    smallOn_congr (hSmallU.mono (tcube_mono S q.1 _ (by norm_num))) hVU
  have hloc := hKer S hSL hM hR hme heM he (le_trans (le_max_left _ _) hm) hRe' hD (wideDom_univ S)
    V V (fun _ _ _ => rfl) α α₁ hα hα₁ h32 haK' q hq hSmallV
  rw [scalarCubeDir_univ hM hR hme heM hD hq] at hloc
  obtain ⟨B, u, huG, -, -, -, hGp, H, -, -, hbond⟩ := hcube S hM hR hme heM (r := 0)
    (inD_of_inDdir S hM hR hD hq) (by norm_num) he hSL (le_trans (le_max_right _ _) hm) hRe' V α α₁ hα hα₁ h32 haC'
    hSmallV
  have hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  have hWS2 : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖ :=
    fun y hy x Z => (hWSf y hy x).2 Z
  have hθ := thetaC_pos S N
  have hHB := gwB_HB_frame hme heM hD hG κ V hVc hWS2 hq B u hu (δ := dsf0 S) H hGp hbond (KcC_nonneg S N)
    hθ.le hloc hθ.le (thetaC_le_dsf0 S N) le_rfl hεp hsum
  -- the constant at `α₁ = 18L²(α + α₁) ≤ a`
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM with hTd
  have hδ0 : 0 ≤ dsf0 S := (dsf0_pos S).le
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hCN : (0 : ℝ) ≤ 4 * N * (T.L : ℝ) ^ 4 := by positivity
  have hαα : 0 ≤ 18 * (S.L : ℝ) ^ 2 * (α + α₁) := by positivity
  have hCg := Cg_mono T hδ0 hCs hCN hαα haC'
  have hA : gwAConst (N := N) S (Real.sqrt N * Cg T (dsf0 S) (Csc T N) (4 * N * (T.L : ℝ) ^ 4)
        (18 * (S.L : ℝ) ^ 2 * (α + α₁))) (dsf0 S) ≤
      gwAConst (N := N) S (Real.sqrt N * Cg T (dsf0 S) (Csc T N) (4 * N * (T.L : ℝ) ^ 4) aC) (dsf0 S) := by
    unfold gwAConst
    have ha0 := (SequenceAverages.a0_pos S).le
    have hk : 0 ≤ 2 * SequenceAverages.a0 S * Real.sqrt N := by positivity
    have hk2 : 0 ≤ (S.L : ℝ) ^ 2 * Real.exp (4 * (7 / 8 * dsf0 S)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hCg (Real.sqrt_nonneg (N : ℝ))
    have h3 := mul_le_mul_of_nonneg_left h1 hk
    have h4 := mul_le_mul_of_nonneg_right h3 hk2
    calc _ = 2 * SequenceAverages.a0 S * Real.sqrt N * (Real.sqrt N * Cg T (dsf0 S) (Csc T N)
            (4 * N * (T.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁))) *
            ((S.L : ℝ) ^ 2 * Real.exp (4 * (7 / 8 * dsf0 S))) := by ring
      _ ≤ 2 * SequenceAverages.a0 S * Real.sqrt N * (Real.sqrt N * Cg T (dsf0 S) (Csc T N)
            (4 * N * (T.L : ℝ) ^ 4) aC) * ((S.L : ℝ) ^ 2 * Real.exp (4 * (7 / 8 * dsf0 S))) := h4
      _ = _ := by ring
  have hc0 : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have hHB' := HB_mono_b hHB (gwBConst_mono S hc0 (KcC_nonneg S N) hA)
    (fun f y => (sourceKind_isBlockNorm (N := N) (S := S)).nonneg _ f y)
  have hUV : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = V μ x :=
    fun μ x h1 h2 => (hVU μ x h1 h2).symm
  rw [gwB_loc hme heM hD hG κ hq he hnn hRMT hnT U V hUV]
  exact hHB'

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

open scoped Classical in
/-- **The family of `ℬ_{□,κ}`** with the radius `2`, sources → sources. -/
theorem gwB_family (G : GaugeGroup N) (hG : G.LieInput) (κ : Fin 4) (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (RW : ℕ) (hRW : 2 ≤ RW) {cw c b θ : ℝ}
    (hcw : cw ≤ c) (hb : 0 ≤ b) (hθ : 0 < θ)
    (hIn : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → CubeIn hme heM hD hG hq U)
    (hHB : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (sourceKind (N := N) (S := S)) sourceKind U (gwB hme heM hD hG κ U hq) (enl q 6) b (-3) θ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, 2)]) ∧
      IsWalkFamily G sourceKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) b (-3) θ ω (fun _ => b)
        (fun q => oneCubeT (hD := hD) (fun q hq U => gwB hme heM hD hG κ U hq) q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeT (hD := hD) (fun q hq U => gwB hme heM hD hG κ U hq) q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
            oneCubeT (hD := hD) (fun q hq U => gwB hme heM hD hG κ U hq) q Φ) := by
  have hn : ∀ U f y, 0 ≤ (sourceKind (N := N) (S := S)).blk U f y :=
    fun U f y => (sourceKind_isBlockNorm (N := N) (S := S)).nonneg U f y
  refine one_cube_family G 2 hRW sourceKind sourceKind cw b (-3) θ hb hθ hn (fun _ _ => rfl) (fun _ _ => rfl)
    (hb_zero _ _ source_zero hn hb (-3) θ) _ ?_ ?_ ?_ ?_
  · intro q hq U U' hUU
    exact gwB_loc hme heM hD hG κ hq he hnn (cubeT_RM hme heM hD hq he) (cubeT_nT hme heM hD hq hm2) U U' hUU
  · intro q hq U v hΦ f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨hQG, hKF, hKM, hK⟩ := hIn q hq _ α α₁ hα hα₁ hc hs
    exact gwB_analyticAt hme heM hD hG κ hq he (cubeT_mM hme heM hD hq hm2) hnn U v hQG hKF hKM hK f
  · intro q hq Φ u hu hΦ hΦ' f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨β, β₁, hβ, hβ₁, hc', hs'⟩ := qsmall_le hcw hΦ'
    exact gwB_gauge hme heM hD hG κ hq he (cubeT_mM hme heM hD hq hm2) hnn Φ.U u hu
      (hIn q hq _ α α₁ hα hα₁ hc hs).1 (hIn q hq _ β β₁ hβ hβ₁ hc' hs').1 f
  · intro q hq Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact hHB q hq Φ.U α α₁ hα hα₁ hc hs

end WalkFamilies
end CoreLean

end
