module

public import CoreLean.GQ4

@[expose] public section

/-! # `lem:g-walks`: the block bound of `𝒵^ρ_□ = Z_□G'_□𝒬¹_□` at a configuration with the frame data

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): `𝒵^ρ_□ = Z_□G'_□𝒬¹_□` has the constants of
`𝒵_□`. In the identity of `R_G` the factor `𝒬¹_□` is `Q'^*Eχ_□C_□χ` (`gwQ1E`). The argument of `𝒵_□` (`Z1_single`,
`Z1_HB_frame`) applies with `A = Eχ_□C_□χ` in place of `Eh_□C_□h_□E`: the values of `A` vanish where `χ_□` does, hence
outside `2M_wa_j` of the centre (`chiC_near`), and single data `Zδ_{y'}` give `0` unless `y' ∈ □`, `χ(y') ≠ 0`.
* `Qsd_HB_single_sum`: `Q'^*Aν = Σ_{y'}Q'^*A(ν(y')δ_{y'})` for every `A` with a block bound from data into data;
* `gwQ1EA_HB`, `gwZR`, `gwZR_apply`, `gwZR_single_zero`, `gwZR_single`, `gwZR_HB_frame`. -/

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
/-- **`Q'^*Aν = Σ_{y'}Q'^*A(ν(y')δ_{y'})`** for a map `A` of data with a block bound: `A` vanishes at the points of
`𝐁` on data vanishing there, and `Q'^*` reads the points of `𝐁` only. -/
lemma Qsd_HB_single_sum {S : SeqDom} (U : Config N (SequenceAverages.N0 S))
    {A : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)} {X : Set (Site (SequenceAverages.N0 S))} {b : ℝ} {p : ℤ}
    {θ : ℝ} (hA : HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U A X b p θ)
    (f : Site (SequenceAverages.N0 S) → Mat) :
    Qsd S U (A f) = ∑ y' : Bp S, Qsd S U (A (Pi.single y'.1 (f y'.1))) := by
  rw [← map_sum, ← map_sum]
  refine Qsd_congr_detB U fun z hz => ?_
  set d : Site (SequenceAverages.N0 S) → Mat := f - ∑ y' : Bp S, Pi.single y'.1 (f y'.1) with hdd
  have hd : ∀ y'' : Bp S, d y''.1 = 0 := fun y'' => by
    show f y''.1 - (∑ y' : Bp S, Pi.single y'.1 (f y'.1) : Site (SequenceAverages.N0 S) → Mat) y''.1 = 0
    rw [Finset.sum_apply, Finset.sum_eq_single y'']
    · simp
    · intro y' _ hne
      have : y''.1 ≠ y'.1 := fun h => hne (Subtype.ext h).symm
      simp [Pi.single_eq_of_ne this]
    · intro h; exact absurd (Finset.mem_univ _) h
  set y : Bp S := ⟨z, hz⟩
  have h0 : A d z = 0 := by
    by_cases hX : y.1 ∈ X
    · have h1 := hA.2.2 d y hX
      have hs : ∀ y'' ∈ Finset.univ.filter (fun y'' : Bp S => y''.1 ∈ X),
          Real.exp (-(θ * S.dF y.1 y''.1)) * (pointDataKind (N := N) (S := S)).blk U d y'' = 0 := fun y'' _ => by
        show _ * ‖d y''.1‖ = 0
        rw [hd, norm_zero, mul_zero]
      rw [Finset.sum_eq_zero hs, mul_zero] at h1
      exact norm_le_zero_iff.1 h1
    · have h1 := hA.2.1 d y hX
      exact norm_eq_zero.1 h1
  have e : A d = A f - A (∑ y' : Bp S, Pi.single y'.1 (f y'.1)) := map_sub A f _
  rw [e, Pi.sub_apply, sub_eq_zero] at h0
  exact h0

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "a2" => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))

open scoped Classical in
/-- **The block bound of `Eχ_□C_□χ` in `□̃⁴`**, `(√N·√N K_c a₀⁴, −4, θ)`. -/
theorem gwQ1EA_HB {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {Kc θ : ℝ}
    (hKc : 0 ≤ Kc) (hθ : 0 ≤ θ) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc
          (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b)
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b'))) * hs Z)) :
    HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U (gwQ1EA hme heM hD hG U q) (enl q 4)
      (Real.sqrt N * (Real.sqrt N * Kc * SequenceAverages.a0 S ^ 4)) (-4) θ :=
  bb_comp_left_pt (gwQ1A_HB hme heM hD hG U hKc hθ hq hloc) (Real.sqrt_nonneg _) (corner_pt (S := S) hG DD).2

/-- **`𝒵^ρ_□ = Z_□G'_□𝒬¹_□`**, `𝒬¹_□ = Q'^*Eχ_□C_□χ`, from data to sources. -/
def gwZR {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) : Op :=
  Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
    gwQ1E hme heM hD hG U q

lemma gwZR_apply {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S)) (f : Fine → Mat) :
    gwZR hme heM hD hG hq U f = Zq hM hR (inD_of_inDdir S hM hR hD hq) hme heM U
      (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (Qsd S U (gwQ1EA hme heM hD hG U q f))) := by
  have ha : a2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  unfold gwZR
  simp only [Module.End.mul_apply, Zop, Gqaop, LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ ha,
    one_smul]
  rfl

/-- **`𝒵^ρ_□(Zδ_{y'}) = 0` when `χ(y') = 0`.** -/
lemma gwZR_single_zero {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S)) (y' : Fine) (Z : Mat)
    (h0 : inC hM hR (q := q) y' = 0) : gwZR hme heM hD hG hq U (Pi.single y' Z) = 0 := by
  classical
  have hz : hmulL (inC hM hR (q := q)) (Pi.single y' Z : Fine → Mat) = 0 := by
    funext z
    change ((inC hM hR (q := q) z : ℝ) : ℂ) • (Pi.single y' Z : Fine → Mat) z = 0
    by_cases hzy : z = y'
    · rw [hzy, h0]; simp
    · rw [Pi.single_eq_of_ne hzy, smul_zero]
  show (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U)
      (Qsd S U (blockSiteCorner hG S DD (chiq hM hR q (blockDirichletLocalInv hM hR hme heM hD hG U q
        (hmulL (inC hM hR (q := q)) (Pi.single y' Z)))))) = 0
  rw [hz]
  simp only [map_zero]

open scoped Classical in
/-- **`𝒵^ρ_□` on single data**: at `y'' ∈ □̃⁶`,
`‖𝒵^ρ_□(Zδ_{y'})‖_{y''} ≤ zConst·a_{j(y'')}^{-4}e^{-(θ/4)d(y'', y')}‖Z‖`. -/
theorem gwZR_single (hM3 : 3 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (V : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x (Z : Mat), ‖Ad (V μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq, ∀ x (Z : Mat),
      ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x) Z‖ ≤ 2 * ‖Z‖ ∧
        ‖Ad (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR1 : 1 ≤ S.R)
    {K θ c : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hc : 0 ≤ c)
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
    (hθδ : θ ≤ 7 / 8 * δ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(θ / 2 * dB S y z)) ≤ c)
    (y' : Bp S) (Z : Mat) (y'' : Bp S) (hy'' : y''.1 ∈ enl q 6) :
    nrmB S (gwZR hme heM hD hG hq V (Pi.single y'.1 Z)) y'' ≤
      zConst S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4))
        (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4)) c θ *
        WalkLocal.vectorBlockSpacing S y''.1 ^ (-4 : ℤ) * (Real.exp (-(θ / 2 / 2 * S.dF y''.1 y'.1)) * ‖Z‖) := by
  have hsM := sM_pos (S := S) q.1
  have hCl0 : 0 ≤ Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
      (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
      (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) :=
    mul_nonneg (Real.sqrt_nonneg _) (CoreLean.WalkLocal.consts_nonneg (N := N) H).1
  have hbE : 0 ≤ Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4) := by positivity
  have hZ0 := zConst_nonneg S θ hCl0 hbE hc
  have hv'' := zpow_nonneg (WalkLocal.vectorBlockSpacing_pos S y''.1).le (-4 : ℤ)
  have hRHS : 0 ≤ zConst S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4))
        (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4)) c θ *
        WalkLocal.vectorBlockSpacing S y''.1 ^ (-4 : ℤ) * (Real.exp (-(θ / 2 / 2 * S.dF y''.1 y'.1)) * ‖Z‖) :=
    mul_nonneg (mul_nonneg hZ0 hv'') (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  by_cases h0 : inC hM hR (q := q) y'.1 = 0
  · rw [gwZR_single_zero hme heM hD hG hq V y'.1 Z h0]
    exact (nrmB_le_of le_rfl fun x _ => by simp).trans hRHS
  -- the data point lies in `□`
  have hyc : dist (S.ef y'.1) (cubeC hM hR (q := q)) ≤ sM S q.1 := inC_ne hM hR h0
  have hy'sc : S.toDomSeq.sc y'.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hNear : ∀ y, dist (S.ef y) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 → (q.1 : ℕ) ≤ S.toDomSeq.sc y + 1 :=
    fun y hy => sc_ge_of_near hM hR (inD_of_inDdir S hM hR hD hq) (by linarith)
  have hy''c : dist (S.ef y''.1) (cubeC hM hR (q := q)) ≤ (((6 : ℕ) : ℝ) + 1) * sM S q.1 := hy''
  have hy''sc : S.toDomSeq.sc y''.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by push_cast at hy''c; linarith)
  -- the block bound of `A = Eχ_□C_□χ`
  have hA := gwQ1EA_HB hme heM hD hG V hK hθ hq hloc
  -- the local bound of `G'_□𝒬¹_□(Zδ_{y'})`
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
  -- the value of `Z_□w`
  have hBs0 : 0 ≤ Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
      (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
      (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) *
      (2 * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4))) * (S.L : ℝ) ^ 8 *
      Real.exp θ * c :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCl0 (by linarith)) (by positivity)) (Real.exp_pos _).le) hc
  have hv' := zpow_nonneg (WalkLocal.vectorBlockSpacing_pos S y'.1).le (-4 : ℤ)
  have hr := Zq_val_far hM hR (inD_of_inDdir S hM hR hD hq) hme heM V hU (fun y hy x _ Z => hWS y hy x Z)
    (fun y hy x _ Z => hWT y hy x Z) (fun z => dF_bc_le S z)
    (fun z => dF_bcT_le hM hR (inD_of_inDdir S hM hR hD hq) hme heM z)
    (fun z μ => ⟨(dF_nbr_le hRM2 z μ).1.trans (by norm_num), (dF_nbr_le hRM2 z μ).2.trans (by norm_num)⟩) hR1
    (Qsd S V (gwQ1EA hme heM hD hG V q (Pi.single y'.1 Z))) (y' := y'.1) (by linarith) hy'sc
    hBs0 (mul_nonneg hv' (norm_nonneg Z)) (by linarith : (0 : ℝ) ≤ θ / 2) (fun z' => hw z') y''
  have hvb := vbs_ratio (j := q.1) (hNear y'.1 (by linarith)) hy''sc
  rw [gwZR_apply hme heM hD hG hq]
  refine hr.trans ?_
  have hg : WalkLocal.vectorBlockSpacing S y'.1 ^ (-4 : ℤ) * ‖Z‖ ≤
      (S.L : ℝ) ^ 8 * WalkLocal.vectorBlockSpacing S y''.1 ^ (-4 : ℤ) * ‖Z‖ :=
    mul_le_mul_of_nonneg_right hvb (norm_nonneg _)
  calc _ ≤ 32 * (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ
          (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) *
          (2 * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4))) * (S.L : ℝ) ^ 8 *
          Real.exp θ * c * Real.exp (6 * (θ / 2)) *
          ((S.L : ℝ) ^ 8 * WalkLocal.vectorBlockSpacing S y''.1 ^ (-4 : ℤ) * ‖Z‖)) *
        Real.exp (-(θ / 2 / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) *
        Real.exp (-(θ / 2 / 2 * S.dF y''.1 y'.1)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg
            (mul_nonneg hBs0 (Real.exp_pos _).le)) (by norm_num)) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = _ := by unfold zConst; ring

end WalkFamilies
end CoreLean

end
