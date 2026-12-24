module

public import CoreLean.GQ4
public import CoreLean.FF6
public import CoreLean.GWW1
public import CoreLean.GridUnits
public import CoreLean.GridSBI3

@[expose] public section

/-! # The one-cube terms of the family of `G` under grid maps

The terms of one cube of the family of `G` (`thm:walk-structure`, `lem:g-walks`) satisfy `eq:walk-locality`: from the
transport of `G_□` on the ball (`WGrid.vectorCubeGreen_transport`) and of the multiplications by `h_□`
(`WGrid.HL_transport`), the term `F_□ = h_□G_□h_□` of `G₀` corresponds at the cubes with `CubeOK`
(`WGrid.gwF_transport`); the factors of `𝒵^ρ_□`, `𝒵^{ρ'}_□` and `𝒵^P_□` correspond likewise.
* `WGrid.gwF_transport`, `WGrid.inC_transport`, `WGrid.ZG_transport`, `WGrid.ZGG_transport`, `WGrid.mem_ball_of_le2`,
  `WGrid.gwQ1A_transport`, `WGrid.gwQ1EA_transport`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- **`F_□ = h_□G_□h_□` at corresponding cubes**: the term of the image cube applied to the transported form is the
transported term, for `R_d + 2P ≤ ρ_B`. -/
theorem gwF_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR}
    (hq : G.CubeOK U U' q) (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (u : Form1 N (SequenceAverages.N0 G.T)) :
    gwF G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportF1 G.X u) =
      G.τ.transportF1 G.X (gwF G.hM G.hR G.hme G.heM G.hD hG U q u) := by
  set Ω := ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) with hΩdef
  have hΩsub : ∀ z, hWDir _ G.hM G.hR G.hD q z ≠ 0 → z ∈ Ω := fun z hz =>
    enl_zero_subset_ballC G.hme G.heM q (G.hjT hq) (hWDir_ne_enl G.hD q hz)
  -- the inner factor `h_□u`, carried by the ball of `G_□`
  set w := HL (hWDir _ G.hM G.hR G.hD q) u with hwdef
  have hwΩ : G.τ.transportF1 G.X w = G.τ.transportF1L Ω w := by
    funext ν
    refine (G.τ.transportL_eq_X (w _) fun z hz => ?_).symm
    show ((hWDir _ G.hM G.hR G.hD q z : ℝ) : ℂ) • u _ z = 0
    by_cases h0 : hWDir _ G.hM G.hR G.hD q z = 0
    · rw [h0]; simp
    · exact absurd (hΩsub z h0) hz
  -- `G_□w` vanishes off the ball
  have hGΩ : G.τ.transportF1L Ω (vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q w) =
      G.τ.transportF1 G.X (vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q w) := by
    funext ν
    exact G.τ.transportL_eq_X _ fun z hz => G.vectorCubeGreen_supp hG hq w _ hz
  show HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q))
      (vectorCubeGreen G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
        (HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q)) (G.τ.transportF1 G.X u))) =
    G.τ.transportF1 G.X (HL (hWDir _ G.hM G.hR G.hD q) (vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q w))
  rw [G.HL_transport hq, hwΩ, ← G.vectorCubeGreen_transport hG hq hρd w, hGΩ, G.HL_transport hq]

/-- **The multiplication by `inC` (the indicator of the ball of the radius `M a_j` about the centre) under the
transport on `X`.** -/
lemma inC_transport {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    hmulL (inC G.hM' G.hR' (q := G.cm q)) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (hmulL (inC G.hM G.hR (q := q)) f) := by
  obtain ⟨hΩX, -, hΩ'⟩ := G.ball_map hq (G.hjT hq)
  have hqn := hq.2.2.1
  have href := hq.2.2.2.1
  have hci := hq.2.2.2.2.1
  have hsM' : sM G.T' (G.cm q).1 = sM G.T q.1 := by
    show ((G.S'.L ^ G.mw : ℕ) : ℝ) * sp G.S'.L G.S'.k q.1 = ((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1
    rw [G.hL, G.hk]
  -- `M a_j` lies inside the ball of the radius `ρ₀`
  have hin : ∀ {d : ℝ}, d ≤ sM G.T q.1 → d ≤ (G.DL q (G.hjT hq)).ρ 0 := fun {d} hd => by
    have hsp : ∀ l, 0 ≤ sp G.T.L G.T.k l := fun l => (sp_pos (k := G.T.k) G.T.Lpos l).le
    have hs := Finset.sum_nonneg (fun l (_ : l ∈ Finset.Ico 0 (q.1 : ℕ)) => hsp l)
    have hsM := sM_pos (S := G.T) q.1
    have h0 : (0 : ℝ) ≤ 2 * ((G.T.L ^ G.e : ℕ) : ℝ) * ∑ l ∈ Finset.Ico 0 (q.1 : ℕ), sp G.T.L G.T.k l := by positivity
    show d ≤ (5 + ((0 : ℕ) : ℝ)) * sM G.T q.1 + 2 * ((G.T.L ^ G.e : ℕ) : ℝ) *
      ∑ l ∈ Finset.Ico 0 (q.1 : ℕ), sp G.T.L G.T.k l
    push_cast at h0 ⊢
    linarith
  refine mul_transport G.τ _ _ (fun z hz => ?_) (fun y hy => ?_) (fun z hz h1 => ?_) f
  · have hzΩ : z ∈ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) := by
      by_contra hfar
      apply hz
      unfold inC
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hfar (hin h))
    exact ⟨hΩX hzΩ, hΩX hzΩ, hΩX hzΩ⟩
  · have hyΩ : y ∈ ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0) := by
      by_contra hfar
      apply hy
      unfold inC
      refine ite_eq_right_of_eq_false _ _ (eq_false fun h => hfar ?_)
      rw [hsM'] at h
      exact hin h
    obtain ⟨x, hx, rfl⟩ := hΩ' y hyΩ
    exact ⟨x, hΩX hx, rfl⟩
  · have hd := G.τ.dist_cubeC_map (hM' := G.hM') (hR' := G.hR') G.hk G.hL rfl q (by omega) href hci hz
    unfold inC
    rw [hd, hsM']

/-- **`a₀²Z_□G'_□` under the transport on `X`**, on any function (`Z1_transport` without its third factor). -/
theorem ZG_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (v : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    Zop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq.2.1) U'
        (Gqaop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq.2.1) U' (G.τ.transportL G.X v)) =
      G.τ.transportL G.X (Zop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq.1) U
        (Gqaop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq.1) U v)) := by
  have ha : (((SequenceAverages.a0 G.T' : ℝ) : ℂ) ^ 2)⁻¹ = (((SequenceAverages.a0 G.T : ℝ) : ℂ) ^ 2)⁻¹ := by
    rw [G.a0_eq]
  obtain ⟨hGa, hGs⟩ := G.Gqa_transport hq v
  rw [hGa]
  show (((SequenceAverages.a0 G.T' : ℝ) : ℂ) ^ 2)⁻¹ • ZqL G.hM' G.hR' G.hme G.heM'
      (inD_of_inDdir _ G.hM' G.hR' G.hD' hq.2.1) U' (G.τ.transportL G.X _) =
    G.τ.transportL G.X ((((SequenceAverages.a0 G.T : ℝ) : ℂ) ^ 2)⁻¹ • ZqL G.hM G.hR G.hme G.heM
      (inD_of_inDdir _ G.hM G.hR G.hD hq.1) U _)
  rw [ha, G.ZqL_transport hq hρd _ fun z hz => (G.ball_facts hq (hGs z hz)).2.2.2.1, map_smul]

/-- **`a₀²Z_□G'_□G'_□` under the transport on `X`**, on any function. -/
theorem ZGG_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (v : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    Zop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq.2.1) U'
        (Gqaop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq.2.1) U'
          (Gqaop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq.2.1) U' (G.τ.transportL G.X v))) =
      G.τ.transportL G.X (Zop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq.1) U
        (Gqaop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq.1) U
          (Gqaop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq.1) U v))) := by
  rw [(G.Gqa_transport hq v).1]
  exact G.ZG_transport hq hρd _

/-- **The sites within `2Ma_j` of the centre lie in the ball of `G'_□` and `C_□`.** -/
lemma mem_ball_of_le2 {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)}
    (hz : dist (G.T.ef z) (cubeC G.hM G.hR (q := q)) ≤ 2 * sM G.T q.1) :
    z ∈ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) := by
  have hsp : ∀ l, 0 ≤ sp G.T.L G.T.k l := fun l => (sp_pos (k := G.T.k) G.T.Lpos l).le
  have hs := Finset.sum_nonneg (fun l (_ : l ∈ Finset.Ico 0 (q.1 : ℕ)) => hsp l)
  have hsM := sM_pos (S := G.T) q.1
  have h0 : (0 : ℝ) ≤ 2 * ((G.T.L ^ G.e : ℕ) : ℝ) * ∑ l ∈ Finset.Ico 0 (q.1 : ℕ), sp G.T.L G.T.k l := by positivity
  show dist (G.T.ef z) (cubeC G.hM G.hR (q := q)) ≤ (5 + ((0 : ℕ) : ℝ)) * sM G.T q.1 + 2 * ((G.T.L ^ G.e : ℕ) : ℝ) *
    ∑ l ∈ Finset.Ico 0 (q.1 : ℕ), sp G.T.L G.T.k l
  push_cast at h0 ⊢
  linarith

/-- **`χ_□C_□χ` under the transport on `X`** (`χ` the indicator `inC`). -/
theorem gwQ1A_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    gwQ1A G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (gwQ1A G.hme G.heM G.hD hG U q f) := by
  have hsM := sM_pos (S := G.T) q.1
  have hball : ∀ z, hmulL (inC G.hM G.hR (q := q)) f z ≠ 0 →
      z ∈ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) := fun z hz => by
    refine G.mem_ball_of_le2 hq ?_
    by_contra hfar
    apply hz
    show ((inC G.hM G.hR (q := q) z : ℝ) : ℂ) • f z = 0
    unfold inC
    rw [if_neg fun h => hfar (by linarith)]
    simp
  show chiq (N := N) G.hM' G.hR' (G.cm q) (blockDirichletLocalInv G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
      (hmulL (inC G.hM' G.hR' (q := G.cm q)) (G.τ.transportL G.X f))) =
    G.τ.transportL G.X (chiq (N := N) G.hM G.hR q (blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q
      (hmulL (inC G.hM G.hR (q := q)) f)))
  rw [G.inC_transport hq, G.localInv_X hG hq _ hball,
    show chiq (N := N) G.hM' G.hR' (G.cm q) = hmulL (chiC G.hM' G.hR' (q := G.cm q)) from rfl, G.chi_transport hq]
  rfl

/-- **`Eχ_□C_□χ` under the transport on `X`.** -/
theorem gwQ1EA_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    gwQ1EA G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (gwQ1EA G.hme G.heM G.hD hG U q f) := by
  have hnear : ∀ x, gwQ1A G.hme G.heM G.hD hG U q f x ≠ 0 → G.NearC q (G.Rd q.1 : ℤ) x := fun x hx => by
    refine (G.ball_facts hq (G.mem_ball_of_le2 hq ?_)).2.2.2.1
    by_contra hfar
    apply hx
    show ((chiC G.hM G.hR (q := q) x : ℝ) : ℂ) • blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q
      (hmulL (inC G.hM G.hR (q := q)) f) x = (0 : Matrix (Fin N) (Fin N) ℂ)
    unfold chiC
    rw [if_neg hfar]
    simp
  show blockSiteCorner hG G.T' (G.T'.ef ⁻¹' Set.univ) (gwQ1A G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportL G.X f)) =
    G.τ.transportL G.X (blockSiteCorner hG G.T (G.T.ef ⁻¹' Set.univ) (gwQ1A G.hme G.heM G.hD hG U q f))
  rw [G.gwQ1A_transport hG hq f, G.corner_transport hG hq _ hnear]

end WGrid

end GridMaps
end CoreLean
