module

public import CoreLean.ClippedCubeFineOps
public import CoreLean.GA3

@[expose] public section

/-! # `lem:g-walks`: `𝒜_{□,κ}` at the configurations small on `□̃⁹`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968). `𝒜_{□,κ} = D_κπG_qQ'^*χ` reads the configuration
on the bonds of `□̃⁵`: `G_q` does (`Gqa_loc`); `Q'^*χ` at a site whose block centre lies in `□̃⁴` reads the transports
within that block (`Qsd_congr_at`, `ball_enl5`), and at the other sites its argument vanishes; `D_κ` at a site `x` reads
the link at `x`, and both values of `πG_q` entering the difference vanish unless `x` is near the Dirichlet domain of the
cube, where `x` and `x + e_κ` lie in `□̃⁵` (`nearD_cubeDir_mem`). At a configuration small on `□̃⁹` the frame `V` of
`frame_global` agrees with it on `□̃⁵` and has links in `G^c` and transports at most doubling the norms, and the frame of
the local sequence at `V` (`clipped_cube_fine_ops_U`) gives the inputs of `gwA_HB_frame` with `α₁ = 18L²(α + α₁) ≤ a` and
`δ = δ_sf,0`; `C_g` is increasing in its last argument (`Cg_mono`).
* `HB_mono_b`, `Cg_mono`, `piGq_off`, `gwA_loc`, `gwA_HB_adm`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open scoped Classical in
/-- **A block bound with a larger constant.** -/
lemma HB_mono_b {S : SeqDom} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}
    {U : Config N (SequenceAverages.N0 S)} {T : E₁ → E₂} {X : Set (Site (SequenceAverages.N0 S))} {b b' : ℝ} {p : ℤ}
    {δ : ℝ} (h : HasBlockBound κ₁ κ₂ U T X b p δ) (hb : b ≤ b') (hn : ∀ f y, 0 ≤ κ₁.blk U f y) :
    HasBlockBound κ₁ κ₂ U T X b' p δ := by
  refine ⟨h.1, h.2.1, fun f y hy => (h.2.2 f y hy).trans ?_⟩
  have hs : 0 ≤ ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ X),
      Real.exp (-(δ * S.dF y.1 y'.1)) * κ₁.blk U f y' :=
    Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hn f y')
  have hv := zpow_nonneg (WalkLocal.vectorBlockSpacing_pos S y.1).le p
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hv) hs

omit [NeZero N] in
/-- **`C_g` is increasing in its last argument.** -/
lemma Cg_mono (T : SeqDom) {δ₁ Cs CN α₁ α₁' : ℝ} (hδ : 0 ≤ δ₁) (hCs : 0 ≤ Cs) (hCN : 0 ≤ CN) (hα : 0 ≤ α₁)
    (hle : α₁ ≤ α₁') : Cg T δ₁ Cs CN α₁ ≤ Cg T δ₁ Cs CN α₁' := by
  have hC2 := (SFBounds.consts_nonneg T hδ hCs hCN hα).1
  unfold Cg
  have hL : (0 : ℝ) ≤ (T.L : ℝ) := by positivity
  have h1 : 24 * α₁ * (T.L : ℝ) ^ 2 * C2 T δ₁ Cs CN ≤ 24 * α₁' * (T.L : ℝ) ^ 2 * C2 T δ₁ Cs CN := by
    have : 0 ≤ (T.L : ℝ) ^ 2 * C2 T δ₁ Cs CN := by positivity
    nlinarith
  have h2 : 0 ≤ 16 * (T.L : ℝ) ^ 5 * Real.exp (2 * δ₁) * Cs := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) h2

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

/-- **`πG_q` vanishes outside the local Dirichlet domain.** -/
lemma piGq_off {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (g : Fine → Mat) {x : Fine}
    (hx : x ∉ scalarCubeDir (S := S) hM hR hme heM hD q) :
    ((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM hD hq U) g x = 0 := by
  have h0 : Gqaop hM hR hme heM hD hq U g x = 0 := by
    unfold Gqaop
    rw [LinearMap.smul_apply, Pi.smul_apply]
    exact (congrArg _ (Gp'_supp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U
      (scalarCubeDir (S := S) hM hR hme heM hD q) g hx)).trans (smul_zero _)
  show piF0 hG Set.univ (Gqaop hM hR hme heM hD hq U g) x = 0
  have hp0 : piProj hG (0 : Mat) = 0 := by simpa using proj_smul hG 0 (0 : Mat)
  simp [piF0, h0, hp0]

/-- **`𝒜_{□,κ}` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma gwA_loc {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l)
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) :
    gwA hme heM hD hG κ U hq = gwA hme heM hD hG κ U' hq := by
  classical
  have hGq := Gqa_loc hme heM hD hq he hRMT hnT U U' hUU
  have hQ : ∀ f : Fine → Mat, Qsd S U (hmulL (inC hM hR (q := q)) f) = Qsd S U' (hmulL (inC hM hR (q := q)) f) := by
    intro f
    funext x
    by_cases hx : bc S.toDomSeq x ∈ enl q 4
    · exact Qsd_congr_at hnn _ hUU x (fun z hz => ball_enl5 hD hq hx z hz)
    · have h0 : inC hM hR (q := q) (bc S.toDomSeq x) = 0 := by
        by_contra h
        apply hx
        have := inC_ne hM hR h
        have hs := sM_pos (S := S) q.1
        show dist (S.ef (bc S.toDomSeq x)) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
        push_cast; linarith
      rw [Qsd_val, Qsd_val]
      change Ad _ (((inC hM hR (q := q) (bc S.toDomSeq x) : ℝ) : ℂ) • f (bc S.toDomSeq x)) =
        Ad _ (((inC hM hR (q := q) (bc S.toDomSeq x) : ℝ) : ℂ) • f (bc S.toDomSeq x))
      rw [h0]; simp [Ad]
  refine LinearMap.ext fun f => ?_
  show DdL true U κ (((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM hD hq U)
      (Qsd S U (hmulL (inC hM hR (q := q)) f))) =
    DdL true U' κ (((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM hD hq U')
      (Qsd S U' (hmulL (inC hM hR (q := q)) f)))
  rw [hGq, hQ f]
  set w := ((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM hD hq U')
    (Qsd S U' (hmulL (inC hM hR (q := q)) f)) with hw
  funext x
  rw [DdL_apply, DdL_apply, Dd_true, Dd_true]
  by_cases hxN : x ∈ nearD S (scalarCubeDir (S := S) hM hR hme heM hD q)
  · have h5 : x ∈ enl q 5 := nearD_cubeDir_mem hme heM hD hq S hxN (by rw [dinf_self'']; omega)
    have h5' : x + unit _ κ ∈ enl q 5 := nearD_cubeDir_mem hme heM hD hq S hxN (by
      have h := dinf_add_unit x κ
      omega)
    simp only [Dfw, hUU κ x h5 h5']
  · have hx0 : x ∉ scalarCubeDir (S := S) hM hR hme heM hD q := fun h =>
      hxN (mem_nearD_of_mem h)
    have hx1 : x + unit _ κ ∉ scalarCubeDir (S := S) hM hR hme heM hD q := fun h =>
      hxN ⟨_, h, by
        have h1 := SFBounds.dinf_add_unit' S x κ
        first
          | exact h1
          | exact (Blocks.dinf_comm _ _).trans_le h1⟩
    have e0 : w x = 0 := piGq_off hme heM hD hG U' hq _ hx0
    have e1 : w (x + unit _ κ) = 0 := piGq_off hme heM hD hG U' hq _ hx1
    simp only [Dfw, e0, e1]
    simp [Ad]

/-- **The block bound of `𝒜_{□,κ}` in `□̃⁶` at the configurations small on `□̃⁹`**, with numbers depending on `G`, `N`
and `h₀ = (L − 1)/2` only. -/
theorem gwA_HB_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (κ : Fin 4) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c a : ℝ, 0 < c ∧ 0 ≤ a ∧ ∀ S : SeqDom, hS S = h₀ →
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
        HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U (gwA hme heM hD hG κ U hq) (enl q 6)
          (gwAConst (N := N) S (Real.sqrt N * Cg (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (dsf0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
            (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
            (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) a)
            (dsf0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))) 1
          (7 / 8 * dsf0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨mC, hmC, aC, KoW, CW', haC, hcube⟩ := clipped_cube_fine_ops_U G hGc hG (NeZero.pos N) hconn (2 * h₀ + 1) hL3
  obtain ⟨cG, hcG, hGlob⟩ := frame_global G hGc hG hconn h₀ hh₀
  set Lr : ℝ := ((2 * h₀ + 1 : ℕ) : ℝ) with hLr
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  refine ⟨mC, hmC, min cG (min (1 / 32) (aC / (18 * Lr ^ 2))), aC,
    lt_min hcG (lt_min (by norm_num) (by positivity)), haC.le, ?_⟩
  intro S hSh hRM hnn hM hR e m' hme heM he hm hRe ΩD hD hWD q hq hRMT hnT U α α₁ hα hα₁ hc hU
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hcG' : α + α₁ ≤ cG := hc.trans (min_le_left _ _)
  have h32 : α + α₁ ≤ 1 / 32 := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haC' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aC := by
    have h1 : α + α₁ ≤ aC / (18 * Lr ^ 2) := hc.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpos : 0 < 18 * Lr ^ 2 := by positivity
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hSmallU : SmallOn G S q.1 (enl q 9) U α α₁ := smallOn_of_smallCfg hU
  obtain ⟨V, hVU, hVc, -, hWSf, -⟩ := hGlob S hSh hRM hnn hM hR hme heM hD hq U hα hα₁ hcG' hU
  have hSmallV : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V α α₁ :=
    smallOn_congr (hSmallU.mono (tcube_mono S q.1 _ (by norm_num))) hVU
  obtain ⟨B, u, huG, -, -, -, hGp, H, hbond⟩ := hcube S hM hR hme heM hD Fact.out hq
    he hSL hm hRe' V α α₁ hα hα₁ h32 haC' hSmallV
  have hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  have hWS : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖ :=
    fun y hy x Z => ((hWSf y hy x).2 Z).2
  have hHB := gwA_HB_frame hme heM hD hG κ V hVc hWS hq B u hu H hGp hbond
  -- the constant at `α₁ = 18L²(α + α₁) ≤ a`
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM with hTd
  have hδ0 : 0 ≤ dsf0 T := by unfold dsf0; positivity
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hCN : (0 : ℝ) ≤ 4 * N * (T.L : ℝ) ^ 4 := by positivity
  have hαα : 0 ≤ 18 * (S.L : ℝ) ^ 2 * (α + α₁) := by positivity
  have hCg := Cg_mono T hδ0 hCs hCN hαα haC'
  have hconst : gwAConst (N := N) S (Real.sqrt N * Cg T (dsf0 T) (Csc T N) (4 * N * (T.L : ℝ) ^ 4)
        (18 * (S.L : ℝ) ^ 2 * (α + α₁))) (dsf0 T) ≤
      gwAConst (N := N) S (Real.sqrt N * Cg T (dsf0 T) (Csc T N) (4 * N * (T.L : ℝ) ^ 4) aC) (dsf0 T) := by
    unfold gwAConst
    have ha0 := (SequenceAverages.a0_pos S).le
    have hk : 0 ≤ 2 * SequenceAverages.a0 S * Real.sqrt N := by positivity
    have hk2 : 0 ≤ (S.L : ℝ) ^ 2 * Real.exp (4 * (7 / 8 * dsf0 T)) := by positivity
    have := mul_le_mul_of_nonneg_left hCg (Real.sqrt_nonneg (N : ℝ))
    have h3 := mul_le_mul_of_nonneg_left this hk
    have h4 := mul_le_mul_of_nonneg_right h3 hk2
    calc _ = 2 * SequenceAverages.a0 S * Real.sqrt N * (Real.sqrt N * Cg T (dsf0 T) (Csc T N)
            (4 * N * (T.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁))) *
            ((S.L : ℝ) ^ 2 * Real.exp (4 * (7 / 8 * dsf0 T))) := by ring
      _ ≤ 2 * SequenceAverages.a0 S * Real.sqrt N * (Real.sqrt N * Cg T (dsf0 T) (Csc T N)
            (4 * N * (T.L : ℝ) ^ 4) aC) * ((S.L : ℝ) ^ 2 * Real.exp (4 * (7 / 8 * dsf0 T))) := h4
      _ = _ := by ring
  have hHB' := HB_mono_b hHB hconst (fun f y => norm_nonneg _)
  have hUV : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = V μ x :=
    fun μ x h1 h2 => (hVU μ x h1 h2).symm
  rw [gwA_loc hme heM hD hG κ hq he hnn hRMT hnT U V hUV]
  exact hHB'

end WalkFamilies
end CoreLean

end
