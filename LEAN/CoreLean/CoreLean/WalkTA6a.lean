module

public import CoreLean.WalkTA4b
public import CoreLean.WalkFieldLocal

@[expose] public section

/-! # The output stage of a transposed walk in the block norm of sources in divergence form

BALABAN_CORE.tex, l. 9826. For the output `ψ = c·Σ_i E'_□(w_i)` of the transposed factor of the output cube `□`, the
block norm `(a₀a_j)^{-1}(‖ψ‖_{∞,Δ̃(y)} + [ψ]_{β;y})` of `(0, ψ, 0)` reads the configuration on the closed ball of
radius `L^{j(y)}` about `y` only (`divKind_congr`), and it vanishes if `ψ` does on that ball (`divKind_psi_vanish`).
If the ball meets the support of the cutoff of `□`, it lies in `□̃⁵`, where `U` agrees with a frame configuration `V`;
at `V` the values and the Hölder norms of the pieces are bounded by `output_factor_val` and `output_factor_hold`, and
the transports in `Δ̃(y)` by `ball_transport`, so `divKind_zero_psi_zero_le` gives `output_stage`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The modulus `[F]_{β;y}` reads the configuration on the closed ball of radius `L^{j(y)}` about `y` only.** -/
lemma localHolder_congr (hLT : 10 < S.L ^ S.mT) {U V : Config N (SequenceAverages.N0 S)} (y : Bp S)
    (hUV : ∀ μ x, Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf (x + unit _ μ) y.1 ≤ S.L ^ S.toDomSeq.sc y.1 → U μ x = V μ x)
    {ι : Type*} (F : ι → Fine → Mat) (β : ℝ) :
    localHolder U β F y = localHolder V β F y := by
  unfold localHolder
  refine congrArg sSup (Set.ext fun t => ?_)
  simp only [Set.mem_setOf_eq]
  refine exists_congr fun k => exists_congr fun x => exists_congr fun x' => exists_congr fun γ => ?_
  refine and_congr_right fun hx => and_congr_right fun hx' => and_congr_right fun _ => and_congr_right fun hγ => ?_
  rw [hol_congr_ball hLT y hUV hγ hx hx']

/-- **The block norm of a source in divergence form reads the configuration near `Δ̃(y)` only.** -/
lemma divKind_congr (hLT : 10 < S.L ^ S.mT) {U V : Config N (SequenceAverages.N0 S)} (y : Bp S)
    (hUV : ∀ μ x, Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf (x + unit _ μ) y.1 ≤ S.L ^ S.toDomSeq.sc y.1 → U μ x = V μ x) (β : ℝ)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    (divKind (N := N) (S := S) β).blk U s y = (divKind (N := N) (S := S) β).blk V s y := by
  dsimp only [divKind]
  rw [localHolder_congr hLT y hUV, localHolder_congr hLT y hUV]

/-- **The block norm of `(0, ψ, 0)` vanishes if `ψ` vanishes on `Δ̃(y)`.** -/
lemma divKind_psi_vanish (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (y : Bp S) (ψ : Fine → Mat)
    (hψ : ∀ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ψ x = 0) :
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)), ψ, (0 : Form1 N (SequenceAverages.N0 S)))
      y ≤ 0 := by
  have ha : 0 ≤ (SequenceAverages.a0 S * aB S y)⁻¹ :=
    inv_nonneg.2 (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le
  have h1 : supSet (0 : Form1 N (SequenceAverages.N0 S)) (blockOf y : Set Fine) ≤ 0 :=
    supSet_zero (ι := Fin 4) _
  have h2 : supSet (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) (blockTilde y) ≤ 0 :=
    supSet_zero (ι := Fin 4 × Fin 4) _
  have h3 : localHolder U β (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) y ≤ 0 :=
    localHolder_zero U β (ι := Fin 4 × Fin 4) y
  have h4 : supSet (fun _ : Unit => ψ) (blockTilde y) ≤ 0 :=
    supSet_le _ _ le_rfl fun x hx => by
      rw [show (fun _ : Unit => ψ x) = 0 from funext fun _ => hψ x hx, norm_zero]
  have h5 : localHolder U β (fun _ : Unit => ψ) y ≤ 0 :=
    Real.sSup_nonpos (by
      rintro t ⟨k, x, x', γ, hx, hx', -, -, rfl⟩
      show ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) (ψ x') - ψ x‖ ≤ 0
      rw [hψ x hx, hψ x' hx']
      simp only [Ad, mul_zero, zero_mul, sub_zero, norm_zero, le_refl])
  change supSet (0 : Form1 N (SequenceAverages.N0 S)) (blockOf y : Set Fine) +
    (SequenceAverages.a0 S * aB S y)⁻¹ *
      (supSet (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) (blockTilde y) +
        localHolder U β (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) y +
        supSet (fun _ : Unit => ψ) (blockTilde y) + localHolder U β (fun _ : Unit => ψ) y) ≤ 0
  have hin : supSet (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) (blockTilde y) +
      localHolder U β (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) y +
      supSet (fun _ : Unit => ψ) (blockTilde y) + localHolder U β (fun _ : Unit => ψ) y ≤ 0 := by linarith
  have := mul_le_mul_of_nonneg_left hin ha
  linarith

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

variable [NeZero N]

open Classical in
/-- **The output stage of a transposed walk**: for the transposed factor `E'_□` of the output cube at a configuration
agreeing on `□̃⁵` with a frame configuration `V`, and any inputs `w_i`,
`blk(0, c·Σ_iE'_□w_i, 0)_y ≤ (a₀a_y)^{-1}‖c‖(B + 96L²(KE + 257B))Σ_iΣ_{p ∈ □}e^{-δd(y,p)}[w_i]_p`,
`E = e^{8δL³}`. -/
theorem output_stage (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) (hΩ : ∀ x : Fine, S.ef x ∈ ΩD)
    {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (r : Cube S hM hR)
    (hUV : ∀ μ x, x ∈ tcube S r.1 (cubeC hM hR (q := r)) 5 →
      x + unit _ μ ∈ tcube S r.1 (cubeC hM hR (q := r)) 5 → U μ x = V μ x)
    (hData : RetainedScalarWalkData S hM hR hme heM hD V α) (hVT : ∀ y : Bp S, VectorBlockTransports S V y 2)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {B K : ℝ} (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) (hK0 : 0 ≤ K)
    (hK : (1 + 12 * S.L * α) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1 S C₁ + 1) *
      Qc S N (dsf0 S) β * PE S S N (dsf0 S) C₁ C₂) ≤ K)
    (c : ℂ) {ι : Type*} (s : Finset ι) (w : ι → Fine → Mat) (y : Bp S) :
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
        c • ∑ i ∈ s, scalarDirichletTransposeFactor hM hR hme heM hD U r (w i),
        (0 : Form1 N (SequenceAverages.N0 S))) y ≤
      (SequenceAverages.a0 S * aB S y)⁻¹ *
        (‖c‖ * (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B))) *
        ∑ i ∈ s, ∑ p ∈ ptsB hM hR r, Real.exp (-(dsf0 S * S.dF y.1 p.1)) * nrmB S (w i) p := by
  have hEq : ∀ i, scalarDirichletTransposeFactor hM hR hme heM hD U r (w i) =
      scalarDirichletTransposeFactor hM hR hme heM hD V r (w i) := fun i => by
    rw [transpose_factor_local hM hR hme heM hD U V hM₃ hm he hR₀ hwide r hUV]
  simp only [hEq]
  set Fv := fun g => scalarDirichletTransposeFactor hM hR hme heM hD V r g with hFv
  set ψ : Fine → Mat := c • ∑ i ∈ s, Fv (w i) with hψ
  have hds := dsf0_pos S
  set E := Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) with hE
  set Sw := ∑ i ∈ s, ∑ p ∈ ptsB hM hR r, Real.exp (-(dsf0 S * S.dF y.1 p.1)) * nrmB S (w i) p with hSw
  have hSw0 : 0 ≤ Sw := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun p _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have ha : 0 ≤ (SequenceAverages.a0 S * aB S y)⁻¹ :=
    inv_nonneg.2 (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le
  have hRhs : 0 ≤ (SequenceAverages.a0 S * aB S y)⁻¹ *
      (‖c‖ * (B + 96 * (S.L : ℝ) ^ 2 * (K * E + 257 * B))) * Sw := by positivity
  by_cases hnear : ∃ x2, Blocks.dinf x2 y.1 ≤ S.L ^ S.toDomSeq.sc y.1 ∧ hWDir S hM hR hD r x2 ≠ 0
  swap
  · push_neg at hnear
    refine (divKind_psi_vanish U β y ψ fun x hx => ?_).trans hRhs
    have hz : ∀ i ∈ s, Fv (w i) x = 0 := fun i _ => by
      change (hWDir S hM hR hD r x : ℂ) • (_ : Mat) = 0
      rw [hnear x hx.le, Complex.ofReal_zero, zero_smul]
    change c • (∑ i ∈ s, Fv (w i)) x = 0
    rw [Finset.sum_apply, Finset.sum_eq_zero hz, smul_zero]
  obtain ⟨x2, hx2, h0⟩ := hnear
  -- the closed ball of `y` lies in `□̃⁵`
  have hqD : (toDomainsDirichlet S hM hR hD).InD r := by
    by_contra h
    exact h0 (by simp [hWDir, Domains.hpu, h])
  have hqt := inD_of_inDdir S hM hR hD hqD
  have hball : ∀ x, Blocks.dinf x y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
      x ∈ tcube S r.1 (cubeC hM hR (q := r)) 5 := by
    intro x hx
    have hpow : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by positivity
    have hd := near_of_close hM hR hqt hM₃ (y' := y.1) (x2 := x2) (x' := x2) (by exact_mod_cast hx2)
      (by rw [dinf_self'' S]; omega) (dir_cutoff_ne_zero hM hR hD h0) (p := x)
      (by have : (Blocks.dinf x y.1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by exact_mod_cast hx
          linarith)
    change dist (S.ef x) (cubeC hM hR (q := r)) ≤ ((5 : ℕ) + 1 : ℝ) * sM S r.1
    have := sM_pos (S := S) r.1
    push_cast
    linarith
  rw [divKind_congr hLT y (fun μ x h1 h2 => hUV μ x (hball x h1) (hball _ h2)) β]
  -- the bounds at the frame configuration
  have hRM8 := hData.region_size
  have hA1 : ∀ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ‖ψ x‖ ≤ ‖c‖ * (B * Sw) := by
    intro x hx
    change ‖c • (∑ i ∈ s, Fv (w i)) x‖ ≤ _
    rw [norm_smul, Finset.sum_apply]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
    rw [hSw, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      output_factor_val hM hR hme heM hD V V hM₃ hm he hR₀ hwide hC₁ hLip hC₂ hSecond r
        (fun _ _ _ _ => rfl) hData hB hCoef (w i) y x hx
  have hA2 : ∀ p : Bp S, (∃ z, Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 ∧
      Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1) → holderNorm S.L (S.toDomSeq.sc p.1) V β
        (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • ψ x) ≤ ‖c‖ * (K * E * Sw) := by
    rintro p ⟨z0, hz0y, hz0p⟩
    obtain ⟨hdyp, -, -⟩ := near_points hRM3 hz0y hz0p
    have e1 : (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • ψ x) =
        fun (_ : Unit) x => c • ∑ i ∈ s, ((determiningCutoff p x : ℝ) : ℂ) • Fv (w i) x := by
      funext _ x
      change _ • (c • (∑ i ∈ s, Fv (w i)) x) = _
      rw [Finset.sum_apply, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    rw [e1]
    refine (holderNorm_const_smul_le V _ β c _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (SFBounds.holderNorm_sum_le S s _).trans ?_
    rw [hSw, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (output_factor_hold hM hR hme heM hD V V hM₃ hm he hR₀ hwide hΩ hLT hC₁ hLip hC₂ hSecond r
      (fun _ _ _ _ => rfl) hData hβ₀ hβ₁ hK0 hK (w i) p).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    have hsh := exp_shift (S := S) (dsf0 S) hds.le y.1 p.1 q.1
    have hE' : Real.exp (dsf0 S * S.dF y.1 p.1) ≤ E :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hdyp hds.le)
    have hexp : Real.exp (-(dsf0 S * S.dF p.1 q.1)) ≤ E * Real.exp (-(dsf0 S * S.dF y.1 q.1)) :=
      hsh.trans (mul_le_mul_of_nonneg_right hE' (Real.exp_pos _).le)
    have hn := nrmB_nonneg (S := S) (w i) q
    calc K * (Real.exp (-(dsf0 S * S.dF p.1 q.1)) * nrmB S (w i) q) ≤
          K * ((E * Real.exp (-(dsf0 S * S.dF y.1 q.1))) * nrmB S (w i) q) := by gcongr
      _ = _ := by ring
  have hT := ball_transport hLT y (hVT y)
  have h := divKind_zero_psi_zero_le hRM8 V hβ₀.le hβ₁.le y ψ (A₁ := ‖c‖ * (B * Sw))
    (A₂ := ‖c‖ * (K * E * Sw)) (Γ := 2 ^ 8) (by positivity) (by positivity) (by positivity) hA1 hA2 hT
  refine h.trans (le_of_eq ?_)
  ring

end CoreLean.WalkFamilies
