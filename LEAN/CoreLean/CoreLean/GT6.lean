module

public import CoreLean.GT5
public import CoreLean.GU4
public import CoreLean.SBW20

@[expose] public section

/-! # `lem:g-walks`: `𝒯⁵_{□,κ}` reads `𝐔` on `□̃⁵`, and its block bound at the configurations small on `□̃⁹`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968), `𝒯⁵_□`.
* `gwT5_loc`: `𝒯⁵_{□,κ}` reads `𝐔` on the bonds of `□̃⁵`: `𝒢_□` (`gwG_locT`), `G_q` (`Gqa_loc`), `C_□`
  (`localInv_loc`), `Q'_□` and its transpose `Q'^*_□` of the local sequence (`cube_local_inputs`: `Q'_□` is the same
  operator at the two configurations), and `D_κ` on the output of `πG_q`, which vanishes off the neighbours of `Ω_D^□`.
* `gwT5_HB_adm`: at a configuration small on `□̃⁹` the frame `V` of `frame_global` agrees with `𝐔` on `□̃⁵`; at `V` the
  frame of the local sequence (`cube_fine_ops_U`) gives the local block bounds of `G'_□` and `D_κG'_□` (`hGT_of`,
  `GpT_ker`; `hDGT_of`, `GpT_ker_Dfw`) and the unit of the local kernel, `clipped_cube_block_kernel` gives the kernel
  bound of `C_□`, and the transports of the local sequence at `V` lie in `G^c` with `‖Ad‖ ≤ 2` (`frame_global`);
  `gwT5_HB_local` at `V` transfers to `𝐔` by `gwT5_loc`. The rate `ρ ≤ min(θ_C, ⅞δ_sf,0, κ_𝒢)`, the smallness
  `32 log L/(RL^M) ≤ ρ` of the spacing of the local sequence, the two summations, and the block bound of `𝒢_□` are
  hypotheses, discharged with the choice of the constants of `lem:g-walks`.
* `t5Const`, `t5Const_mono`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox
  WalkIdentities

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The constant of the block bound of `𝒯⁵_{□,κ}`** (`gwT5_HB_local`): the two parts of `T₅` with the gains
`e^{-(ρ/4)D}`, `e^{-(ρ/2)D}`, `D = M_w/(8L³)`, the read-out `L_□e^{ρ/4}`, and `a₀b_𝒢c` from `𝒢_□`. -/
def t5Const (S : SeqDom) (N : ℕ) (LT bGT bDT Kc cT ρ bG cS : ℝ) : ℝ :=
  (cT * LT ^ 2 * (bDT * 2 * (cT * LT ^ 2 * (Real.sqrt N * Kc * (2 * bGT)) *
      Real.exp (-(ρ / 2 / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))))) +
    cT * LT ^ 2 * (bDT * 2 * (cT * LT ^ 2 * (Real.sqrt N * Kc * (2 * bGT *
      Real.exp (-(ρ / 2 * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))))))) *
    LT * Real.exp (2 * (ρ / 2 / 2 / 2)) * (SequenceAverages.a0 S * bG * cS)

omit [NeZero N] in
/-- **`t5Const` is increasing in the constant of `D_κG'_□`.** -/
lemma t5Const_mono (S : SeqDom) (N : ℕ) {LT bGT bDT bDT' Kc cT ρ bG cS : ℝ} (hLT : 0 ≤ LT) (hbGT : 0 ≤ bGT)
    (hKc : 0 ≤ Kc) (hcT : 0 ≤ cT) (hbG : 0 ≤ bG) (hcS : 0 ≤ cS) (hbDT : bDT ≤ bDT') :
    t5Const S N LT bGT bDT Kc cT ρ bG cS ≤ t5Const S N LT bGT bDT' Kc cT ρ bG cS := by
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := (SequenceAverages.a0_pos S).le
  unfold t5Const
  gcongr

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

/-- **`𝒯⁵_{□,κ}` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma gwT5_loc {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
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
    gwT5 hme heM hD hG κ U hq = gwT5 hme heM hD hG κ U' hq := by
  classical
  have hGq := Gqa_loc hme heM hD hq he hRMT hnT U U' hUU
  obtain ⟨-, -, hQp⟩ := cube_local_inputs hme heM hD hq he hRMT hnT U U' hUU
  have hQd : Qd (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U =
      Qd (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U' := by
    unfold Qd; rw [hQp]
  have hQsd : Qsd (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U =
      Qsd (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U' := by
    unfold Qsd QpseqStar; rw [hQp]
  have hCl : blockSiteInverse hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U =
      blockSiteInverse hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U' := by
    have hL : ∀ W : Config N (SequenceAverages.N0 S), blockDirichletLocalInv hM hR hme heM hD hG W q =
        blockSiteInverse hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (scalarCubeDir (S := S) hM hR hme heM hD q) W := fun W => by
      unfold blockDirichletLocalInv; exact dite_eq_left hq
    rw [← hL U, ← hL U']
    exact localInv_loc hme heM hD hG hq he hRMT hnT U U' hUU
  have hgG := gwG_locT hme heM hD hG hq he hRMT hnT U U' hUU
  have hop : gwT5op hme heM hD hG U hq = gwT5op hme heM hD hG U' hq := by
    simp only [gwT5op]; rw [hGq, hQd, hQsd, hCl]
  refine LinearMap.ext fun J => ?_
  show DdL true U κ (gwT5op hme heM hD hG U hq (gwG hG hM hR hme heM hD U q J)) =
    DdL true U' κ (gwT5op hme heM hD hG U' hq (gwG hG hM hR hme heM hD U' q J))
  rw [hop, hgG]
  obtain ⟨w, hw⟩ : ∃ w, gwT5op hme heM hD hG U' hq (gwG hG hM hR hme heM hD U' q J) =
      ((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U') w := ⟨_, rfl⟩
  rw [hw]
  set w' := ((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U') w with hw'
  funext x
  rw [DdL_apply, DdL_apply, Dd_true, Dd_true]
  by_cases hxN : x ∈ nearD S (scalarCubeDir (S := S) hM hR hme heM hD q)
  · have h5 : x ∈ enl q 5 := nearD_cubeDir_mem hme heM hD hq S hxN (by rw [dinf_self'']; omega)
    have h5' : x + unit _ κ ∈ enl q 5 := nearD_cubeDir_mem hme heM hD hq S hxN (by
      have h := dinf_add_unit x κ
      omega)
    simp only [Dfw, hUU κ x h5 h5']
  · rw [scalarCubeDir_univ hM hR hme heM hD hq] at hxN
    have hx0 : x ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM := fun h =>
      hxN (mem_nearD_of_mem h)
    have hx1 : x + unit _ κ ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM := fun h =>
      hxN ⟨_, h, by
        have h1 := SFBounds.dinf_add_unit' S x κ
        first
          | exact h1
          | exact (Blocks.dinf_comm _ _).trans_le h1⟩
    have e0 : w' x = 0 := piGq_off hme heM hD hG U' hq _ hx0
    have e1 : w' (x + unit _ κ) = 0 := piGq_off hme heM hD hG U' hq _ hx1
    simp only [Dfw, e0, e1]
    simp [Ad]

/-- **`G'_□ = a₀²πG'`** for links and local transports in `G^c` and the local kernel invertible. -/
lemma GpT_val {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hUc : ∀ μ x, U μ x ∈ G.complexified) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
        (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc y) y,
        Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x ∈ G.complexified)
    (hKT : IsUnit (CompressedInverse.ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))))
    (v : Fine → Mat) :
    GpT hM hR (inD_of_inDdir S hM hR hD hq) hme heM hG U v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ
        (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) v) := by
  have h1 : GpT hM hR (inD_of_inDdir S hM hR hD hq) hme heM hG U =
      (piF0 hG Set.univ : Op) * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U :=
    (Gp_T_eq hG hM hR hme heM (inD_of_inDdir S hM hR hD hq) U hUc hWT hKT).1
  rw [h1]
  simp only [Module.End.mul_apply, Gqaop, LinearMap.smul_apply, map_smul]
  rfl

/-- **The block bound of `𝒯⁵_{□,κ}` in `□̃⁶` at the configurations small on `□̃⁹`**, from a block bound
`(b_𝒢, 1, κ_𝒢)` of `𝒢_□` there, at a rate `ρ ≤ min(θ_C, ⅞δ_sf,0, κ_𝒢)` with `32 log L/(RL^M) ≤ ρ` and the
summations on the local and the given sequences. -/
theorem gwT5_HB_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (κ : Fin 4) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c a : ℝ, 0 < c ∧ 0 ≤ a ∧ ∀ S : SeqDom, hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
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
      ∀ (U : Config N (SequenceAverages.N0 S)) {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c →
        smallCfg G q.1 (enl q 9) U α α₁ →
      ∀ {ρ cT cS bG κG : ℝ}, 0 ≤ ρ → ρ ≤ thetaC S N →
        ρ ≤ 7 / 8 * dsf0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) → 0 ≤ bG → ρ ≤ κG →
        32 * (Real.log (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L /
          ((((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
              (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))) ≤ ρ →
        (∀ y : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
          ∑ z : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
            Real.exp (-(ρ / 16 * dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) y z)) ≤ cT) →
        (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 / 2 / 2 / 2 / 2 * dB S y z)) ≤ cS) →
        HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind U (gwG hG hM hR hme heM hD U q) (enl q 4) bG 1 κG →
        HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind U (gwT5 hme heM hD hG κ U hq) (enl q 6)
          (t5Const S N ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ)
            (SequenceAverages.a0 S ^ 2 * Real.sqrt N * (Real.sqrt N *
              Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
                (dsf0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
                (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
                (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4)))
            (SequenceAverages.a0 S ^ 2 * Real.sqrt N * (Real.sqrt N *
              Cg (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
                (dsf0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
                (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
                (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) a))
            (KcC S N) cT ρ bG cS) 0 (ρ / 2 / 2 / 2 / 2 / 2) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨mC, hmC, aC, KoW, CW', haC, hcube⟩ := cube_fine_ops_U G hGc hG (NeZero.pos N) hconn (2 * h₀ + 1) hL3
  obtain ⟨mK, hmK, aK, haK, hKer⟩ := clipped_cube_block_kernel G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨cG, hcG, hGlob⟩ := frame_global G hGc hG hconn h₀ hh₀
  set Lr : ℝ := ((2 * h₀ + 1 : ℕ) : ℝ) with hLr
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  refine ⟨max mC mK, le_trans hmC (le_max_left _ _),
    min cG (min (1 / 32) (min (aC / (18 * Lr ^ 2)) (aK / (18 * Lr ^ 2)))), aC,
    lt_min hcG (lt_min (by norm_num) (lt_min (by positivity) (by positivity))), haC.le, ?_⟩
  intro S hSh hM3 hRM hnn hM hR e m' hme heM he hm hRe hD q hq hRMT hnT U α α₁ hα hα₁ hc hU ρ cT cS bG κG hρ hρθ
    hρδ hbG hρκ hεT hsumT hsum hGB
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hcG' : α + α₁ ≤ cG := hc.trans (min_le_left _ _)
  have h32 : α + α₁ ≤ 1 / 32 := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haC' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aC := by
    have h1 : α + α₁ ≤ aC / (18 * Lr ^ 2) :=
      hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [← hLS]
    have hpos : 0 < 18 * Lr ^ 2 := by positivity
    rw [le_div_iff₀ hpos] at h1
    linarith
  have haK' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aK := by
    have h1 : α + α₁ ≤ aK / (18 * Lr ^ 2) :=
      hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [← hLS]
    have hpos : 0 < 18 * Lr ^ 2 := by positivity
    rw [le_div_iff₀ hpos] at h1
    linarith
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hSmallU : SmallOn G S q.1 (enl q 9) U α α₁ := smallOn_of_smallCfg hU
  obtain ⟨V, hVU, hVc, -, -, hWT⟩ := hGlob S hSh hRM hnn hM hR hme heM hD hq U hα hα₁ hcG' hU
  have hSmallV : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V α α₁ :=
    smallOn_congr (hSmallU.mono (tcube_mono S q.1 _ (by norm_num))) hVU
  obtain ⟨B, u, huG, -, -, hKT, hGp, H, -, -, hbond⟩ := hcube S hM hR hme heM (r := 0)
    (inD_of_inDdir S hM hR hD hq) (by norm_num) he hSL (le_trans (le_max_left _ _) hm) hRe' V α α₁ hα hα₁ h32
    haC' hSmallV
  have hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  have hloc := hKer S hSL hM hR hme heM he (le_trans (le_max_right _ _) hm) hRe' hD (wideDom_univ S)
    V V (fun _ _ _ => rfl) α α₁ hα hα₁ h32 haK' q hq hSmallV
  rw [scalarCubeDir_univ hM hR hme heM hD hq] at hloc
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM with hTd
  have hWTc : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Wf T V y x ∈ G.complexified :=
    fun y hy x _ => (hWT y hy x).1
  have hWST : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf T V y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖ :=
    fun y hy x _ Z => (hWT y hy x).2 Z
  -- `G'_□ = a₀²πG'` for links in `G^c`
  have hGpT := fun v => GpT_val hme heM hD hG V hVc hq hWTc hKT v
  -- the local block bounds of `G'_□` and `D_κG'_□` at the rate `ρ`
  have hd : ∀ y z : Bp T, 0 ≤ dB T y z := fun y z => dB_nonneg _ y z
  have hnB : ∀ (v : Site (SequenceAverages.N0 T) → Mat) y, 0 ≤ nrmB T v y := fun v y => nrmB_nonneg v y
  have hδ0 : 0 ≤ dsf0 T := by unfold dsf0; positivity
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hCN : (0 : ℝ) ≤ 4 * N * (T.L : ℝ) ^ 4 := by positivity
  have hαα : 0 ≤ 18 * (S.L : ℝ) ^ 2 * (α + α₁) := by positivity
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := (SequenceAverages.a0_pos S).le
  have hcnH := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hbGT0 : 0 ≤ SequenceAverages.a0 S ^ 2 * Real.sqrt N * (Real.sqrt N *
      Cv T (dsf0 T) (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) :=
    mul_nonneg (mul_nonneg (pow_nonneg ha0 2) hsN) (mul_nonneg hsN (ScalarHyp.Cv_nonneg H))
  have hbDT0 : 0 ≤ SequenceAverages.a0 S ^ 2 * Real.sqrt N * (Real.sqrt N *
      Cg T (dsf0 T) (Csc T N) (4 * N * (T.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁))) :=
    mul_nonneg (mul_nonneg (pow_nonneg ha0 2) hsN) (mul_nonneg hsN hcnH.2)
  have hGT0 := hGT_of hM hR (inD_of_inDdir S hM hR hD hq) hme heM hG V hGpT
    (fun μ y => GpT_ker hM hR (inD_of_inDdir S hM hR hD hq) hme heM V B u hu H hGp μ y)
  have hGT := BB_rate_mono hd hnB (fun y _ => mul_nonneg hbGT0 (zpow_pos (aB_pos T y) _).le) hρδ hGT0
  have hDGT0 := hDGT_of hM hR (inD_of_inDdir S hM hR hD hq) hme heM hG V hVc hGpT κ
    (fun μ y => GpT_ker_Dfw hM hR (inD_of_inDdir S hM hR hD hq) hme heM V B u hu H hGp hbond κ μ y)
  have hDGT := BB_rate_mono hd hnB (fun y _ => mul_nonneg hbDT0 (zpow_pos (aB_pos T y) _).le) hρδ hDGT0
  -- the block bound of `𝒢_□` at `V`
  have hUV : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = V μ x :=
    fun μ x h1 h2 => (hVU μ x h1 h2).symm
  have hGBV : HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind V (gwG hG hM hR hme heM hD V q) (enl q 4)
      bG 1 κG := by
    rw [← gwG_locT hme heM hD hG hq he hRMT hnT U V hUV]
    exact hGB
  have hHB : HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind V (gwT5 hme heM hD hG κ V hq) (enl q 6)
      (t5Const S N (T.L : ℝ) (SequenceAverages.a0 S ^ 2 * Real.sqrt N * (Real.sqrt N *
          Cv T (dsf0 T) (Csc T N) (4 * N * (T.L : ℝ) ^ 4)))
        (SequenceAverages.a0 S ^ 2 * Real.sqrt N * (Real.sqrt N *
          Cg T (dsf0 T) (Csc T N) (4 * N * (T.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁))))
        (KcC S N) cT ρ bG cS) 0 (ρ / 2 / 2 / 2 / 2 / 2) :=
    gwT5_HB_local hme heM hD hM3 hG κ V hVc hq hWTc hKT hWST hbGT0 (KcC_nonneg S N) hbDT0 hρ hρθ hGT hDGT
      hloc hεT hsumT hbG (by linarith : ρ / 2 / 2 / 2 / 2 ≤ κG) hGBV hsum
  -- the constant at `α₁ = 18L²(α + α₁) ≤ a`
  have hcT : 0 ≤ cT := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB T 0⟩⟩ : Nonempty (Bp T))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumT ⟨y0, hy0⟩)
  have hcS : 0 ≤ cS := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have hCg := Cg_mono T hδ0 hCs hCN hαα haC'
  have hbD : SequenceAverages.a0 S ^ 2 * Real.sqrt N * (Real.sqrt N * Cg T (dsf0 T) (Csc T N)
      (4 * N * (T.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁))) ≤
      SequenceAverages.a0 S ^ 2 * Real.sqrt N * (Real.sqrt N * Cg T (dsf0 T) (Csc T N)
        (4 * N * (T.L : ℝ) ^ 4) aC) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCg hsN) (by positivity)
  have hK := t5Const_mono S N (LT := (T.L : ℝ)) (ρ := ρ) (by positivity) hbGT0 (KcC_nonneg S N) hcT hbG hcS hbD
  have hHB' := HB_mono_b hHB hK (fun f y => (sourceKind1_isBlockNorm (N := N) (S := S)).nonneg V f y)
  rw [gwT5_loc hme heM hD hG κ hq he hRMT hnT U V hUV]
  exact hHB'

end WalkFamilies
end CoreLean

end
