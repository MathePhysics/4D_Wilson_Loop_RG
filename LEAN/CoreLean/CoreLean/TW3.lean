module

public import CoreLean.TW2
public import CoreLean.WalkAS5
public import CoreLean.WalkAS7
public import CoreLean.WalkTA6e

@[expose] public section

/-! # `lem:transposed-walks`(i): the walks of `G′` with their Laplacians form a family

BALABAN_CORE.tex, proof of `lem:transposed-walks`(i) (l. 10154–10156). The block norm of fields with their Laplacians is
`N^Δ_y(u) = N_y(u) + a₀a_y‖Δ_{𝐔}u‖_{∞,Δ(y)}` (`fieldLapKind`, the Laplacian at the physical spacing `a₀`). The first
part is bounded by `walk_fieldNorm_bound`, the second by `walk_lap_bound`: the physical Laplacian of `a₀²G'_ω f` is the
Laplacian at unit spacing of `G'_ωf` (`Lap_scale'`), and its supremum on `Δ(y)` is at most `nrmB` (`lap_sup_le`).
Outside `enl q 4` both parts vanish: the walk term vanishes at the sites within `L^{j(y)}` of `y`
(`walkTerm_zero_near`), and these contain the sites of `Δ(y)` and their neighbours. The constant of the Laplacian,
`scalarWalkLapCoeff`, is at most `LapCoefB`, in which `L^{m_M}` is replaced by `1` and which depends on `L` only.
* `Cuw2b`, `LapCoefB`, `lapCoef_le`, `walkTerm_zero_near`, `fieldLapKind_vanishes`, `fieldLapKind_bound_glue`,
  `family_iL`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

/-- `Cuw2` with `L^{m_M}` replaced by `1`. -/
noncomputable def Cuw2b (S : SeqDom) (N : ℕ) (δ α₁ C1 C2 : ℝ) : ℝ :=
  CDel S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) +
    4 * ((776 * max C1 3 * S.L + 3) * S.L * (1 + 2 * S.L * Real.exp (7 / 8 * δ * (S.L + 4))) *
        Cg S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α₁ +
      (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 * Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4))

/-- The constant of the Laplacian of the walk terms, uniform in the sequences with the same `L`. -/
noncomputable def LapCoefB (S : SeqDom) (N : ℕ) (α C₁ C₂ : ℝ) : ℝ :=
  max 0 (Real.sqrt N * max (Cuw2b S N (dsf0 S) α C₁ C₂) (8 * Cuw1b S N (dsf0 S) α C₁))

lemma CDel_congr {S S' : SeqDom} (h : S.L = S'.L) (δ Cs CN : ℝ) : CDel S δ Cs CN = CDel S' δ Cs CN := by
  unfold CDel; rw [C2_congr h, CF_congr h, h]

lemma LapCoefB_congr {S S' : SeqDom} (h : S.L = S'.L) (N : ℕ) (α C₁ C₂ : ℝ) :
    LapCoefB S N α C₁ C₂ = LapCoefB S' N α C₁ C₂ := by
  unfold LapCoefB Cuw2b
  rw [Cuw1b_congr h, CDel_congr h, Csc_congr h, Cg_congr h, Cv_congr h, dsf0_congr h, h]

lemma LapCoefB_nonneg (S : SeqDom) (N : ℕ) (α C₁ C₂ : ℝ) : 0 ≤ LapCoefB S N α C₁ C₂ := le_max_left _ _

lemma Cuw2_le (S : SeqDom) (N : ℕ) {δ α C1 C2 : ℝ} (hα : 0 ≤ α) (hC2 : 0 ≤ C2) :
    Cuw2 S S N δ α C1 C2 ≤ Cuw2b S N δ α C1 C2 := by
  have hM : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hg := Cg_nonneg' (N := N) S δ α hα
  have hv := Cv_nonneg S N δ
  have hm : (0 : ℝ) ≤ max C1 3 := le_trans (by norm_num) (le_max_right _ _)
  have hdiv : ∀ x : ℝ, 0 ≤ x → x / (S.L : ℝ) ^ S.mM ≤ x := fun x hx => div_le_self hx hM
  have h1 := hdiv ((776 * max C1 3 * S.L + 3) * S.L) (by positivity)
  have h2 := hdiv ((1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4) (by positivity)
  have hA : 0 ≤ (1 + 2 * (S.L : ℝ) * Real.exp (7 / 8 * δ * (S.L + 4))) := by positivity
  unfold Cuw2 Cuw2b
  have k1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hA) hg
  have k2 := mul_le_mul_of_nonneg_right h2 hv
  nlinarith

lemma lapCoef_le (S : SeqDom) (N : ℕ) {α C₁ C₂ : ℝ} (hα : 0 ≤ α) (hC₂ : 0 ≤ C₂) :
    scalarWalkLapCoeff S N (dsf0 S) α C₁ C₂ ≤ LapCoefB S N α C₁ C₂ := by
  unfold scalarWalkLapCoeff LapCoefB
  refine max_le_max le_rfl (mul_le_mul_of_nonneg_left (max_le_max (Cuw2_le S N hα hC₂) ?_) (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_left (Cuw1_le S N _ α C₁) (by norm_num)

variable [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A walk term vanishes at the sites within `L^{j(y)}` of a point `y` outside `enl q 4`.** -/
lemma walkTerm_zero_near {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (hM3 : 3 ≤ S.mM)
    (Δ : Module.End ℂ (Fine → Mat)) (G : Cube S hM hR → Module.End ℂ (Fine → Mat))
    (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (l : List (Cube S hM hR)) (c : ℂ)
    (f : Fine → Mat) (y : Bp S) (hy : y.1 ∉ enl q 4) (p : Fine)
    (hp : Blocks.dinf p y.1 ≤ S.L ^ (S.toDomSeq).sc y.1) :
    (c • WalksG.walkTerm Δ (hCDir (N := N) S hM hR hD) G q l f) p = 0 := by
  have hq' := inD_of_inDdir S hM hR hD hq
  have h0 : hWDir S hM hR hD q p = 0 := by
    by_contra hne
    have hd := near_of_close hM hR hq' hM3 (x2 := p) (x' := p) (y' := y.1) (p := y.1) (by exact_mod_cast hp)
      (by rw [SFBounds.dinf_self'' S]; omega) (dir_cutoff_ne_zero hM hR hD hne)
      (by rw [SFBounds.dinf_self'' S]; push_cast; positivity)
    apply hy
    have := sM_pos (S := S) q.1
    show dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast; linarith
  have hz : ∀ g : Fine → Mat, hCDir (N := N) S hM hR hD q g p = 0 := fun g => by
    show (hWDir S hM hR hD q p : ℂ) • g p = 0
    rw [h0]; simp
  rw [Pi.smul_apply, walkTerm_eq_first_mul, Module.End.mul_apply, hz, smul_zero]

/-- The supremum of a field on `Δ(y)` is at most `nrmB`. -/
lemma lap_sup_le (U : Config N (SequenceAverages.N0 S)) (g : Fine → Mat) (y : Bp S) :
    supSet (fun _ : Unit => g) (blockOf y : Set Fine) ≤ nrmB S g y :=
  sourceKind_le_nrmB U g y

/-- The physical Laplacian of `a₀²w` is the Laplacian of `w` at unit spacing. -/
lemma lap_aC_a0sq (U : Config N (SequenceAverages.N0 S)) (w : Fine → Mat) :
    Lap (PairConcrete.aC S) U ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • w) = Lap 1 U w := by
  funext x
  rw [Lap_scale', Lap_smul_fun, smul_smul]
  have h : ((PairConcrete.aC S) ^ 2)⁻¹ * (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) = 1 :=
    inv_mul_cancel₀ (pow_ne_zero 2 (PairConcrete.aC_ne S))
  rw [h, one_smul]

/-- **Outside `enl q 4` the block norm with the Laplacian of a walk term vanishes.** -/
lemma fieldLapKind_vanishes {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (hM3 : 3 ≤ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (Δ : Module.End ℂ (Fine → Mat)) (G : Cube S hM hR → Module.End ℂ (Fine → Mat))
    (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (l : List (Cube S hM hR)) (c : ℂ)
    (f : Fine → Mat) (y : Bp S) (hy : y.1 ∉ enl q 4) :
    (fieldLapKind (N := N) (S := S) β).blk U (c • WalksG.walkTerm Δ (hCDir (N := N) S hM hR hD) G q l f) y = 0 := by
  have h1 := walkTerm_vanishes_first hD hM3 U β Δ G q hq l c f y hy
  have hz := walkTerm_zero_near hD hM3 Δ G q hq l c f y hy
  have h2 : supSet (fun _ : Unit => Lap (PairConcrete.aC S) U
      (c • WalksG.walkTerm Δ (hCDir (N := N) S hM hR hD) G q l f)) (blockOf y : Set Fine) ≤ 0 := by
    refine supSet_le_of _ _ le_rfl fun x hx => (pi_norm_le_iff_of_nonneg le_rfl).2 fun _ => ?_
    have hx' : Blocks.dinf x y.1 ≤ Blocks.half S.L ((S.toDomSeq).sc y.1) :=
      SFBounds.dinf_le_half S (Finset.mem_coe.1 hx)
    have hhalf := half_succ_le S.L ((S.toDomSeq).sc y.1) S.Lpos
    have hx0 : Blocks.dinf x y.1 ≤ S.L ^ (S.toDomSeq).sc y.1 := by omega
    rw [lap_zero_at _ U _ x (hz x hx0) fun μ =>
      ⟨hz _ ((Blocks.dinf_triangle _ x _).trans (by have := dinf_add_unit x μ; omega)),
        hz _ ((Blocks.dinf_triangle _ x _).trans (by have := dinf_sub_unit x μ; omega))⟩, norm_zero]
  have h3 : 0 ≤ supSet (fun _ : Unit => Lap (PairConcrete.aC S) U
      (c • WalksG.walkTerm Δ (hCDir (N := N) S hM hR hD) G q l f)) (blockOf y : Set Fine) :=
    (sourceKind_isBlockNorm (N := N) (S := S)).nonneg U _ y
  have h4 : supSet (fun _ : Unit => Lap (PairConcrete.aC S) U
      (c • WalksG.walkTerm Δ (hCDir (N := N) S hM hR hD) G q l f)) (blockOf y : Set Fine) = 0 := le_antisymm h2 h3
  show (fieldKind (N := N) (S := S) β).blk U _ y + SequenceAverages.a0 S * WalkLocal.aB S y * _ = 0
  rw [h1, h4, mul_zero, add_zero]

open Classical in
/-- **The bound of the block norm with the Laplacian of `a₀²w`** from the bounds of `N_y(w)` and of `Δw`. -/
lemma fieldLapKind_bound_glue {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} (hM₃ : 3 ≤ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (w f : Fine → Mat) (y : Bp S) (qn : Cube S hM hR)
    (hqn : (toDomainsDirichlet S hM hR hD).InD qn) (n : ℕ) {F Fl t θ Bw r δ : ℝ} (D : Bp S → ℝ)
    (hD0 : ∀ z, 0 ≤ D z)
    (hW : retainedBlockNorm U β (.field 1) (fun _ => w) y ≤
      (SequenceAverages.a0 S)⁻¹ * F * aB S y * t ^ n *
        ∑ z ∈ ptsB hM hR qn, Real.exp (-(r * D z)) * nrmB S f z)
    (hL : nrmB S (Lap 1 U w) y ≤ Fl * t ^ n * ∑ z ∈ ptsB hM hR qn, Real.exp (-(r * D z)) * nrmB S f z)
    (hF0 : 0 ≤ F) (hFl0 : 0 ≤ Fl) (hF : F + Fl ≤ Bw) (ht0 : 0 ≤ t) (ht : t ≤ θ) (hδr : δ ≤ r) :
    (fieldLapKind (N := N) (S := S) β).blk U ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • w) y ≤
      Bw * θ ^ n * WalkLocal.vectorBlockSpacing S y.1 ^ (1 : ℤ) *
        ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl qn (0 + 4)),
          Real.exp (-(δ * D z)) * (sourceKind (N := N) (S := S)).blk U f z := by
  set Tsum := ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl qn (0 + 4)),
    Real.exp (-(δ * D z)) * (sourceKind (N := N) (S := S)).blk U f z with hTsum
  have h1 := fieldKind_bound_glue (hD := hD) hM₃ U β w f y qn hqn n D hD0 hW hF0 le_rfl ht0 ht hδr
  have hS : ∑ z ∈ ptsB hM hR qn, Real.exp (-(r * D z)) * nrmB S f z ≤ Tsum :=
    le_trans (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right hδr (hD0 z)))) (nrmB_nonneg _ _)) (sum_ptsB_le_enl hM₃ hqn U f fun z => δ * D z)
  have hS0 : 0 ≤ ∑ z ∈ ptsB hM hR qn, Real.exp (-(r * D z)) * nrmB S f z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have htn : t ^ n ≤ θ ^ n := pow_le_pow_left₀ ht0 ht n
  have hθn : 0 ≤ θ ^ n := (pow_nonneg ht0 n).trans htn
  have hsp : WalkLocal.vectorBlockSpacing S y.1 = SequenceAverages.a0 S * aB S y := rfl
  have hv0 : 0 ≤ SequenceAverages.a0 S * aB S y :=
    mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
  have h2 : SequenceAverages.a0 S * aB S y * supSet (fun _ : Unit => Lap (PairConcrete.aC S) U
      ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • w)) (blockOf y : Set Fine) ≤
      Fl * θ ^ n * (SequenceAverages.a0 S * aB S y) * Tsum := by
    rw [lap_aC_a0sq]
    have k := (lap_sup_le U (Lap 1 U w) y).trans hL
    have k2 : Fl * t ^ n * ∑ z ∈ ptsB hM hR qn, Real.exp (-(r * D z)) * nrmB S f z ≤ Fl * θ ^ n * Tsum :=
      mul_le_mul (mul_le_mul_of_nonneg_left htn hFl0) hS hS0 (mul_nonneg hFl0 hθn)
    calc SequenceAverages.a0 S * aB S y * supSet (fun _ : Unit => Lap 1 U w) (blockOf y : Set Fine)
        ≤ SequenceAverages.a0 S * aB S y * (Fl * θ ^ n * Tsum) := mul_le_mul_of_nonneg_left (k.trans k2) hv0
      _ = Fl * θ ^ n * (SequenceAverages.a0 S * aB S y) * Tsum := by ring
  have hT0 : 0 ≤ Tsum := hS0.trans hS
  show (fieldKind (N := N) (S := S) β).blk U _ y + SequenceAverages.a0 S * WalkLocal.aB S y * _ ≤ _
  rw [zpow_one, hsp] at h1 ⊢
  have h3 : (F + Fl) * θ ^ n * (SequenceAverages.a0 S * aB S y) * Tsum ≤
      Bw * θ ^ n * (SequenceAverages.a0 S * aB S y) * Tsum :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF hθn) hv0) hT0
  nlinarith

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open Classical in
/-- **The walks of `G'` with their Laplacians form a family of walk terms** (`lem:transposed-walks`(i)). -/
theorem family_iL (G : GaugeGroup N) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (RW : ℕ) (β cw : ℝ) {F Fl t r Bw Cw δ0 : ℝ} {N' : ℕ}
    (hN' : ∀ q, (Finset.univ.filter (scalarDirichletAdjacent hM hR hD q)).card ≤ N')
    (hF0 : 0 ≤ F) (hFl0 : 0 ≤ Fl) (hF : F + Fl ≤ Bw) (ht0 : 0 ≤ t) (ht : t ≤ Cw / (S.L : ℝ) ^ S.mM) (hr : δ0 / 2 ≤ r)
    (hCw : 0 ≤ Cw) (hcond : 2 * (N' : ℝ) * Cw ≤ (S.L : ℝ) ^ S.mM)
    (hBnd : ∀ (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
      (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) (scalarWalk hD RW (wideDom_univ S) q l hq hc).X Φ →
      ∀ (f : Fine → Mat) (y : Bp S), y.1 ∈ enl q 4 →
        retainedBlockNorm Φ.U β (.field 1) (fun _ => WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))
          (hCDir (N := N) S hM hR hD) (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD Φ.U r)) q l f) y ≤
          (SequenceAverages.a0 S)⁻¹ * F * aB S y * t ^ l.length *
            ∑ y' ∈ ptsB hM hR (WalksG.lastCube q l),
              Real.exp (-(r * (scalarWalk hD RW (wideDom_univ S) q l hq hc).dist y.1 y'.1)) * nrmB S f y')
    (hLap : ∀ (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
      (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) (scalarWalk hD RW (wideDom_univ S) q l hq hc).X Φ →
      ∀ (f : Fine → Mat) (y : Bp S), y.1 ∈ enl q 4 →
        nrmB S (Lap 1 Φ.U (WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))
          (hCDir (N := N) S hM hR hD) (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD Φ.U r)) q l f)) y ≤
          Fl * t ^ l.length *
            ∑ y' ∈ ptsB hM hR (WalksG.lastCube q l),
              Real.exp (-(r * (scalarWalk hD RW (wideDom_univ S) q l hq hc).dist y.1 y'.1)) * nrmB S f y')
    (hHolo : ∀ (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
      (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (U : Config N (SequenceAverages.N0 S))
      (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
        Form1 N (SequenceAverages.N0 S))
      {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
      (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))),
      (∀ w, LieCQuad G (v + φ w)) →
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw)
        (scalarWalk hD RW (wideDom_univ S) q l hq hc).X (Quad.move U v) →
      AnalyticAt ℂ (fun w => LinearMap.toContinuousLinearMap
        ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 • WalksG.walkTerm
          (DeltaS S.toDomSeq (Quad.move U (v + φ w)).U (Wf S (Quad.move U (v + φ w)).U)) (hCDir (N := N) S hM hR hD)
          (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD (Quad.move U (v + φ w)).U r)) q l)) 0)
    (hCone : ∀ (ω : RWalk hD RW) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ →
      ∀ z : Cube S hM hR, (z, 0) ∈ ω.cubes → ConeHyp (hM := hM) (hR := hR) z Φ.U) :
    IsWalkFamily G sourceKind (fieldLapKind β) (Qw (hM := hM) (hR := hR) (N := N) G cw) (2 * Bw) 1 (δ0 / 2)
      (fun j : {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
        List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)} =>
          scalarWalk hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2)
      (fun j => Bw * (Cw / (S.L : ℝ) ^ S.mM) ^ j.1.2.length)
      (fun j Φ => LinearMap.toContinuousLinearMap
        ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 • WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))
          (hCDir (N := N) S hM hR hD) (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD Φ.U r)) j.1.1 j.1.2)) := by
  have hMpos : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  have hBw0 : 0 ≤ Bw := (add_nonneg hF0 hFl0).trans hF
  have hθ0 : 0 ≤ Cw / (S.L : ℝ) ^ S.mM := div_nonneg hCw hMpos.le
  refine ⟨fun j => mul_nonneg hBw0 (pow_nonneg hθ0 _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- reads_last
    intro j Φ _ f
    rw [scalarWalk_last]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply]
    rw [walkTerm_reads_last hD _ _ j.1.1 j.1.2 f]
  · -- vanishes_first
    intro j Φ _ f y hy
    rw [scalarWalk_first] at hy
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply]
    exact fieldLapKind_vanishes hD hM₃ Φ.U β _ _ j.1.1 j.2.1 j.1.2 _ f y hy
  · -- bound
    intro j Φ hΦ f y hy
    rw [scalarWalk_first] at hy
    rw [scalarWalk_last]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply]
    exact fieldLapKind_bound_glue hM₃ Φ.U β _ f y (WalksG.lastCube j.1.1 j.1.2)
      (lastCube_inD j.1.1 j.1.2 j.2.1 j.2.2) j.1.2.length
      (fun z => (scalarWalk hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2).dist y.1 z.1)
      (fun z => CoreLean.WalkFamilies.RWalk.dist_nonneg _ _ _) (hBnd j.1.1 j.1.2 j.2.1 j.2.2 Φ hΦ f y hy)
      (hLap j.1.1 j.1.2 j.2.1 j.2.2 Φ hΦ f y hy) hF0 hFl0 hF ht0 ht hr
  · -- local_quad
    intro j Φ Φ' h
    have := walkTerm_local_quad hme heM hD hM₃ hm he hR₀ RW j.1.1 j.1.2 j.2.1 j.2.2 Φ Φ' h
    simp only at this
    rw [this]
  · -- holo
    intro j U v W _ _ φ hφ hadm
    exact hHolo j.1.1 j.1.2 j.2.1 j.2.2 U v φ hφ hadm
  · -- covariant
    intro j Φ u _ hΦ hΦu f
    have hIn : ∀ z ∈ j.1.1 :: j.1.2, (toDomainsDirichlet S hM hR hD).InD z :=
      chain_forall (fun a b h => h.2.1) j.2.1 j.2.2
    have hmem : ∀ z ∈ j.1.1 :: j.1.2, (z, 0) ∈ (scalarWalk hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2).cubes :=
      fun z hz => List.mem_map_of_mem (f := fun c => (c, 0)) hz
    exact walk_cov_glue (β := β) hme heM hD Φ.U u hM₃ he hn2 j.1.1 j.1.2 hIn
      (fun z hz => ⟨hCone _ Φ hΦ z (hmem z hz), hCone _ (Φ.gauge u) hΦu z (hmem z hz)⟩) _ f
  · -- majorant
    intro q r s hs
    refine scalar_walk_majorant hD hN' hBw0 hCw hMpos hcond q s fun j hj => ?_
    have h := hs j hj
    rw [scalarWalk_first] at h
    exact congrArg Prod.fst h

end CoreLean.WalkFamilies
