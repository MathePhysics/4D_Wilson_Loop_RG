module

public import CoreLean.GR3
public import CoreLean.SBW29

@[expose] public section

/-! # `lem:g-walks`: the block bound of `𝒵^{ρ′}_□ = Z_□G'_□G'_□𝒬¹_□` on single data

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): `𝒵^{ρ′}_□` has the constants of `𝒵'_□`. The
argument of `Z2_single` applies with `A = Eχ_□C_□χ`: the first `G'_□` as for `𝒵^ρ_□` (`Gq_single`), the second through
the kernel of `G'_□` on `𝔤^c`-valued inputs (`Gp'_kernel_pi`), since `𝒬¹_□ν = Q'^*E(…)` takes values in `𝔤^c`
(`Qsd_pi_comm`, `pi_corner`) and so does `G'_□𝒬¹_□ν` (`pi_facts`).
* `gwZR2`, `gwZR2_apply`, `gwQ1E_pi`, `gwZR2_single_zero`, `gwZR2_single`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "a2" => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

/-- **`𝒵^{ρ′}_□ = Z_□G_{q}G_{q}𝒬¹_□`**, from data to sources. -/
def gwZR2 {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) : Op :=
  Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
    Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * gwQ1E hme heM hD hG U q

/-- **`𝒵^{ρ′}_□f = a₀²Z_□G'_□G'_□𝒬¹_□f`.** -/
lemma gwZR2_apply {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) :
    gwZR2 hme heM hD hG hq U f = a2 • Zq hM hR (inD_of_inDdir S hM hR hD hq) hme heM U
      (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (gwQ1E hme heM hD hG U q f))) := by
  have ha : a2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  unfold gwZR2
  simp only [Module.End.mul_apply, Zop, Gqaop, LinearMap.smul_apply, map_smul, smul_smul]
  rw [mul_inv_cancel₀ ha, mul_one]
  rfl

/-- **`𝒬¹_□f` takes values in `𝔤^c`.** -/
lemma gwQ1E_pi {G : GaugeGroup N} (hG : G.LieInput) (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S))
    (hWc : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified)
    (f : Fine → Mat) :
    piF0 hG Set.univ (gwQ1E hme heM hD hG U q f) = gwQ1E hme heM hD hG U q f := by
  have h1 := congrArg (fun T : Op => T (blockSiteCorner hG S DD (gwQ1A hme heM hD hG U q f)))
    (Qsd_pi_comm hG S U hWc)
  have h2 := congrArg (fun T : Op => T (gwQ1A hme heM hD hG U q f)) (pi_corner hG S DD)
  simp only [Module.End.mul_apply] at h1 h2
  show piF0 hG Set.univ (Qsd S U (blockSiteCorner hG S DD (gwQ1A hme heM hD hG U q f))) =
    Qsd S U (blockSiteCorner hG S DD (gwQ1A hme heM hD hG U q f))
  rw [h1, h2]

/-- **`𝒵^{ρ′}_□(Zδ_{y'}) = 0` when `χ(y') = 0`.** -/
lemma gwZR2_single_zero {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S)) (y' : Fine) (Z : Mat)
    (h0 : inC hM hR (q := q) y' = 0) : gwZR2 hme heM hD hG hq U (Pi.single y' Z) = 0 := by
  classical
  have hz : hmulL (inC hM hR (q := q)) (Pi.single y' Z : Fine → Mat) = 0 := by
    funext z
    change ((inC hM hR (q := q) z : ℝ) : ℂ) • (Pi.single y' Z : Fine → Mat) z = 0
    by_cases hzy : z = y'
    · rw [hzy, h0]; simp
    · rw [Pi.single_eq_of_ne hzy, smul_zero]
  show (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
      Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U)
      (Qsd S U (blockSiteCorner hG S DD (chiq hM hR q (blockDirichletLocalInv hM hR hme heM hD hG U q
        (hmulL (inC hM hR (q := q)) (Pi.single y' Z)))))) = 0
  rw [hz]
  simp only [map_zero]

open scoped Classical in
/-- **`𝒵^{ρ′}_□` on single data**: at `y'' ∈ □̃⁶`,
`‖𝒵^{ρ′}_□(Zδ_{y'})‖_{y''} ≤ z2Const·a_{j(y'')}^{-2}e^{-(θ/4)d(y'', y')}‖Z‖`. -/
theorem gwZR2_single (hM3 : 3 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (V : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x (Z : Mat), ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hUc : ∀ μ x, V μ x ∈ G.complexified)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWSc : ∀ y ∈ detB S.toDomSeq, ∀ x, Wf S V y x ∈ G.complexified)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq, ∀ x (Z : Mat),
      ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWTc : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq, ∀ x,
      Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x ∈ G.complexified)
    {α : ℝ} (hframe : Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) V α (dsf0 S)))
    (hK : IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V))))
    (hcommT : ∀ f, piF0 hG Set.univ (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V) f) =
      DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V) (piF0 hG Set.univ f))
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR1 : 1 ≤ S.R)
    {K θ c cT : ℝ} (hK0 : 0 ≤ K) (hθ : 0 ≤ θ) (hc : 0 ≤ c) (hcT : 0 ≤ cT)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) V 1 (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (Pi.single b' Z) b) ≤
        K * (((S.L : ℝ) ^ (4 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc
          (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b)
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b'))) * hs Z))
    (B : Fin 4 → Fine → Mat) (u : Fine → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B) α₁
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B))) η
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ)
    (hGp : Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) =
      SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) u *
        Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B))
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
              (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B)))
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) *
        SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun x => (u x)⁻¹))
    (hθδ : θ ≤ 7 / 8 * δ) (hθd : θ ≤ 7 / 8 * dsf0 S)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(θ / 2 * dB S y z)) ≤ c)
    (hsumT : ∀ y : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
      ∑ z : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
        Real.exp (-(θ / 2 * dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) y z)) ≤ cT)
    (y' : Bp S) (Z : Mat) (y'' : Bp S) (hy'' : y''.1 ∈ enl q 6) :
    nrmB S (gwZR2 hme heM hD hG hq V (Pi.single y'.1 Z)) y'' ≤
      z2Const S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4))
        (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4)) c cT
        (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) θ *
        WalkLocal.vectorBlockSpacing S y''.1 ^ (-2 : ℤ) * (Real.exp (-(θ / 2 / 2 * S.dF y''.1 y'.1)) * ‖Z‖) := by
  have hsM := sM_pos (S := S) q.1
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hCl0 : 0 ≤ Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
      (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
      (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) :=
    mul_nonneg (Real.sqrt_nonneg _) (CoreLean.WalkLocal.consts_nonneg (N := N) H).1
  have hbE : 0 ≤ Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4) := by positivity
  have hBl : 0 ≤ Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S)) :=
    mul_nonneg (Real.sqrt_nonneg _) (le_max_left _ _)
  have hZ0 := z2Const_nonneg S θ hCl0 hbE hc hcT hBl
  have hv'' := zpow_nonneg (WalkLocal.vectorBlockSpacing_pos S y''.1).le (-2 : ℤ)
  have hRHS : 0 ≤ z2Const S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4))
        (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4)) c cT
        (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) θ *
        WalkLocal.vectorBlockSpacing S y''.1 ^ (-2 : ℤ) * (Real.exp (-(θ / 2 / 2 * S.dF y''.1 y'.1)) * ‖Z‖) :=
    mul_nonneg (mul_nonneg hZ0 hv'') (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  by_cases h0 : inC hM hR (q := q) y'.1 = 0
  · rw [gwZR2_single_zero hme heM hD hG hq V y'.1 Z h0]
    exact (nrmB_le_of le_rfl fun x _ => by simp).trans hRHS
  -- the geometry of the data point and of `y''`
  have hyc : dist (S.ef y'.1) (cubeC hM hR (q := q)) ≤ sM S q.1 := inC_ne hM hR h0
  have hy'sc : S.toDomSeq.sc y'.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hNear : ∀ y, dist (S.ef y) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 → (q.1 : ℕ) ≤ S.toDomSeq.sc y + 1 :=
    fun y hy => sc_ge_of_near hM hR (inD_of_inDdir S hM hR hD hq) (by linarith)
  have hy''c : dist (S.ef y''.1) (cubeC hM hR (q := q)) ≤ (((6 : ℕ) : ℝ) + 1) * sM S q.1 := hy''
  have hy''sc : S.toDomSeq.sc y''.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by push_cast at hy''c; linarith)
  -- the first `G'_□`
  have hA := gwQ1EA_HB hme heM hD hG V hK0 hθ hq hloc
  have hw := Gq_single V (gwQ1EA hme heM hD hG V q)
    (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) : Op)
    (bc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq)
    (fun z => (S.L : ℝ) ^ (2 * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq.sc z))
    (fun z => by positivity) (fun y => dist (S.ef y) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1) (j := q.1) hNear
    hbE hθ hθδ hCl0 hA
    (fun f y hy => chiC_near hM hR (q := q) _ (fun h0 => hy (gwQ1EA_zero hme heM hD hG V hq f h0)))
    (fun y _ x Z => (hWS y.1 y.2 x Z).2)
    (fun g y₂ hy₂ gs hgs hsupp hb z' => local_value hM hR (inD_of_inDdir S hM hR hD hq) hme heM hM3 V B u hu H hGp
      g y₂.2 hy₂ hgs hsupp hb z')
    (fun z => dF_bc_le S z) hsum y' hy'sc Z
  -- the first `G'_□` takes values in `𝔤^c`
  have hKT : IsUnit (ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V))) := by
    rw [← scalarCubeDir_univ hM hR hme heM hD hq]; exact hK
  obtain ⟨hπ1, -⟩ := pi_facts (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG V
    (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hUc (fun y hy x _ => hWTc y hy x) hKT
  have hwπ := (hπ1 _).trans (congrArg _ (gwQ1E_pi hme heM hD hG q V (fun y hy x _ => hWSc y hy x)
    (Pi.single y'.1 Z)))
  -- the second `G'_□`
  have hP := Gp'_kernel_pi hG hM hR hme heM hD hq V hUc (fun y hy x _ => hWTc y hy x) hframe hK hcommT _ hwπ
  have hBs0 : 0 ≤ Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
      (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
      (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) *
      (2 * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4))) * (S.L : ℝ) ^ 8 *
      Real.exp θ * c :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCl0 (by linarith)) (by positivity)) (Real.exp_pos _).le) hc
  have hv' := zpow_nonneg (WalkLocal.vectorBlockSpacing_pos S y'.1).le (-4 : ℤ)
  have hw2 := second_local_gen (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
    (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
    _ S.dF (fun a b c => S.dF_triangle a b c)
    (fun a b => dF_cube_ge hM hR hme heM (inD_of_inDdir S hM hR hD hq) (r := 0) (by norm_num) a b)
    (J := (q.1 : ℕ) + 1) (fun x => CoreLean.WalkLocal.sc_cube_le_succ hM hR (inD_of_inDdir S hM hR hD hq) hme heM x) (y' := y'.1)
    (Λ := (S.L : ℝ)) hL1 hBs0 hBl (by linarith : (0 : ℝ) ≤ θ / 2) (by linarith : 2 * (θ / 2) ≤ 7 / 8 * dsf0 S)
    (mul_nonneg hv' (norm_nonneg Z)) (fun x => hw x) hP hsumT
  -- `Z_□` on the second `G'_□`
  have hBs2 : 0 ≤ Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S)) *
      (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
        (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
        (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) *
        (2 * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4))) * (S.L : ℝ) ^ 8 *
        Real.exp θ * c) * (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) * cT :=
    mul_nonneg (mul_nonneg (mul_nonneg hBl hBs0) (by positivity)) hcT
  have hr := Zq_val_far hM hR (inD_of_inDdir S hM hR hD hq) hme heM V hU (fun y hy x _ Z => hWS y hy x Z)
    (fun y hy x _ Z => hWT y hy x Z) (fun z => dF_bc_le S z)
    (fun z => dF_bcT_le hM hR (inD_of_inDdir S hM hR hD hq) hme heM z)
    (fun z μ => ⟨(dF_nbr_le hRM2 z μ).1.trans (by norm_num), (dF_nbr_le hRM2 z μ).2.trans (by norm_num)⟩) hR1
    (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (Qsd S V (gwQ1EA hme heM hD hG V q (Pi.single y'.1 Z))))
    (y' := y'.1) (by linarith) hy'sc hBs2 (mul_nonneg hv' (norm_nonneg Z)) (by linarith : (0 : ℝ) ≤ θ / 2)
    (fun z' => hw2 z') y''
  have hvb := vbs_ratio_Z2 (j := q.1) (hNear y'.1 (by linarith)) hy''sc
  -- `𝒵^{ρ′}_□ = a₀²Z_□G'_□G'_□𝒬¹_□`
  rw [gwZR2_apply hme heM hD hG hq]
  refine (nrmB_smul_le _ _ y'').trans ?_
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_
  set Cl := Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
    (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
    (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) with hCld
  set bE := Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4) with hbEd
  set Bl := Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S)) with hBld
  set E6 := Real.exp (6 * (θ / 2)) with hE6
  set EM := Real.exp (-(θ / 2 / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) with hEM
  set Ed := Real.exp (-(θ / 2 / 2 * S.dF y''.1 y'.1)) with hEd
  set v' := WalkLocal.vectorBlockSpacing S y'.1 ^ (-4 : ℤ) with hv'd
  set v'' := WalkLocal.vectorBlockSpacing S y''.1 ^ (-2 : ℤ) with hv''d
  have hK1 : 0 ≤ 32 * Bl * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c) * cT * E6 * EM * Ed * ‖Z‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hBl) hBs0) hcT) (Real.exp_pos (6 * (θ / 2))).le)
      (Real.exp_pos (-(θ / 2 / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))).le)
      (Real.exp_pos (-(θ / 2 / 2 * S.dF y''.1 y'.1))).le) (norm_nonneg Z)
  calc SequenceAverages.a0 S ^ 2 * (32 * (Bl * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c) *
        (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) * cT * E6 * (v' * ‖Z‖)) * EM * Ed)
      = (32 * Bl * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c) * cT * E6 * EM * Ed * ‖Z‖) *
          (SequenceAverages.a0 S ^ 2 * (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) * v') := by ring
    _ ≤ (32 * Bl * (Cl * (2 * bE) * (S.L : ℝ) ^ 8 * Real.exp θ * c) * cT * E6 * EM * Ed * ‖Z‖) *
          ((S.L : ℝ) ^ 8 * v'') := mul_le_mul_of_nonneg_left hvb hK1
    _ = _ := by unfold z2Const; ring

end WalkFamilies
end CoreLean

end
