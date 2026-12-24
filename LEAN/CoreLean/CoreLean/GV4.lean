module

public import CoreLean.GV3
public import CoreLean.SBW43

@[expose] public section

/-! # `lem:g-walks`: `ρ₁` at the configurations small on `□̃⁹`, and its family

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968). As for `ℰ_□` (`Ecomm_HB_adm`): the frame `V`
of `frame_global` agrees with `𝐔` on `□̃⁵`; at `V` the clipped frame and the unit of the local operator
(`clipped_scalar_frame_and_bonds`), the kernel bound of `C_□` (`clipped_cube_block_kernel`) and `DeltaS_comm_pi` give
`gwRho1_HB_frame`, transferred to `𝐔` by `gwRho1_loc`. The smallness `4log L/L^e ≤ θ_C/8` of the spacing of the local
sequence is a hypothesis, discharged with the choice of `m_w`. The family follows from `one_cube_family` with the radius
`0`, data to data.
* `gwRho1_HB_adm`, `gwRho1_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds SFBox CompressedInverse BlockCalc SFAnalytic

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The block bound of `ρ₁` at the configurations small on `□̃⁹`**: in `□̃⁴`, data to data,
`(rho1Const, 0, θ_C/4)`. -/
theorem gwRho1_HB_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
        (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ) →
        4 * (Real.log S.L / ((S.L ^ e : ℕ) : ℝ)) ≤ thetaC S N / 8 →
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
        HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U (gwRho1 hG hM hR hme heM hD U q)
          (enl q 4) (rho1Const S N) 0 (thetaC S N / 4) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨mF, hmF, aF, haF, hFrame⟩ := clipped_scalar_frame_and_bonds G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨mK, hmK, aK, haK, hKer⟩ := clipped_cube_block_kernel G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨cG, hcG, hGlob⟩ := frame_global G hGc hG hconn h₀ hh₀
  set Lr : ℝ := ((2 * h₀ + 1 : ℕ) : ℝ) with hLr
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  refine ⟨max mF mK, le_trans hmF (le_max_left _ _),
    min cG (min (1 / 32) (min (aF / (18 * Lr ^ 2)) (aK / (18 * Lr ^ 2)))),
    lt_min hcG (lt_min (by norm_num) (lt_min (by positivity) (by positivity))), ?_⟩
  intro S hSh hRM hnn hM hR e m' hme heM he hm hRe hlRM hεT hD q hq hRMT hnT U α α₁ hα hα₁ hc hU
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hcG' : α + α₁ ≤ cG := hc.trans (min_le_left _ _)
  have h32 : α + α₁ ≤ 1 / 32 := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haF' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aF := by
    have h1 : α + α₁ ≤ aF / (18 * Lr ^ 2) :=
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
  -- the clipped frame and the unit at `V`
  obtain ⟨hKV, hFr⟩ := hFrame S hSL hM hR hme heM he (le_trans (le_max_left _ _) hm) hRe' hD (wideDom_univ S)
    V V (fun _ _ _ => rfl) α α₁ hα hα₁ h32 haF' q hq hSmallV
  obtain ⟨F, -⟩ := hFr
  have hKV' : IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V))) := by
    have hop : scalarCubeOp hM hR hme heM hD V q =
        (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V) :
          Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) := by
      simp only [scalarCubeOp, dite_eq_left hq]
    rw [hop] at hKV
    exact hKV
  -- the kernel bound of `C_□` at `V`
  have hloc := hKer S hSL hM hR hme heM he (le_trans (le_max_right _ _) hm) hRe' hD (wideDom_univ S)
    V V (fun _ _ _ => rfl) α α₁ hα hα₁ h32 haK' q hq hSmallV
  rw [scalarCubeDir_univ hM hR hme heM hD hq] at hloc
  -- the transports and the commutation of `π` for the local sequence at `V`
  have hWT' : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
        ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖ :=
    fun y hy x _ Z => (hWT y hy x).2 Z
  have hcommT := DeltaS_comm_pi (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG V
    (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V) (fun μ x Z => proj_Ad hG (hVc μ x) Z)
    (fun y hy x _ Z => proj_Ad hG (hWT y hy x).1 Z)
  have hHB := gwRho1_HB_frame hG hM hR hme heM hD V q hq hlRM hεT ⟨F⟩ hKV' hWT' hcommT hloc
  rw [gwRho1_loc hG hM hR hme heM hD hq he hRMT hnT U V fun μ x h1 h2 => (hVU μ x h1 h2).symm]
  exact hHB

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

open scoped Classical in
/-- **The family of `ρ₁ = χ₁X_□(1 − χ₁)C_□χ`** with the radius `0`, data → data. -/
theorem gwRho1_family (G : GaugeGroup N) (hG : G.LieInput) (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (RW : ℕ) {cw c b θ : ℝ} (hcw : cw ≤ c)
    (hb : 0 ≤ b) (hθ : 0 < θ)
    (hIn : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → CubeIn hme heM hD hG hq U)
    (hHB : ∀ (q : Cube S hM hR) (_ : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U (gwRho1 hG hM hR hme heM hD U q) (enl q 4)
        b 0 θ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, 0)]) ∧
      IsWalkFamily G pointDataKind pointDataKind (Qw (hM := hM) (hR := hR) (N := N) G cw) b 0 θ ω (fun _ => b)
        (fun q => oneCubeT (hD := hD) (fun q _ U => gwRho1 hG hM hR hme heM hD U q) q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeT (hD := hD) (fun q _ U => gwRho1 hG hM hR hme heM hD U q) q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
            oneCubeT (hD := hD) (fun q _ U => gwRho1 hG hM hR hme heM hD U q) q Φ) := by
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => by have := hnn l; omega
  refine one_cube_family G 0 (Nat.zero_le _) pointDataKind pointDataKind cw b 0 θ hb hθ
    (pointData_nonneg) (fun _ _ => rfl) (fun _ _ => rfl)
    (hb_zero _ _ pointData_zero pointData_nonneg hb 0 θ) _ ?_ ?_ ?_ ?_
  · intro q hq U U' hUU
    exact gwRho1_loc hG hM hR hme heM hD hq he (cubeT_RM hme heM hD hq he) (cubeT_nT hme heM hD hq hm2) U U' hUU
  · intro q hq U v hΦ f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨hQG, hKF, hKM, -⟩ := hIn q hq _ α α₁ hα hα₁ hc hs
    exact gwRho1_analyticAt hG hM hR hme heM hD hq he (cubeT_mM hme heM hD hq hm2) U v hQG hKF hKM f
  · intro q hq Φ u hu hΦ hΦ' f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨β, β₁, hβ, hβ₁, hc', hs'⟩ := qsmall_le hcw hΦ'
    exact gwRho1_gauge hG hM hR hme heM hD hq he (cubeT_mM hme heM hD hq hm2) hn2 Φ.U u hu
      (hIn q hq _ α α₁ hα hα₁ hc hs).1 (hIn q hq _ β β₁ hβ hβ₁ hc' hs').1 f
  · intro q hq Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact hHB q hq Φ.U α α₁ hα hα₁ hc hs

end WalkFamilies
end CoreLean

end
