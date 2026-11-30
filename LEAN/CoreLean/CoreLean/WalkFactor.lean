/-
`lem:walk-factor`(iii) of BALABAN_CORE.tex on the fine model, at one site and one pair of blocks, in the frame of a
sequence for which the scalar hypotheses hold (`ScalarHyp`, which `cube_fine_ops` gives for the local sequence of a
cube at `e^{i truncD B}`): for `x ∈ Δ(y)`, `λ` supported in `Δ(y')`, `|λ| ≤ Λ`, and a real function `h` with bounds
`m₁`, `m₂` of its first and second differences at `x` and `m₃` of its differences in the block of `x`,
`‖(K'(h)G'λ)(x)‖` is bounded by `e^{-(7/8)δd(y, y')}Λ` times a sum of `m₁a_j`, `m₂a_j²`, and `m₃a_j^{-2}a_j²` terms
(`DeltaS_comm_bound` with the bounds `values`, `gradient`, `Dbw_gradient` of `G'` and `WBound` of the transports).

* `aseq_le_one`: `𝖺_n ≤ 𝖺 = 1`;
* `bc_of_mem_blk`: the block centre of a site of `Δ(y)` is `y`;
* `factor_site`.
-/
import CoreLean.WalkDistance
import CoreLean.SFInterchange

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `𝖺_n ≤ 𝖺` for `𝖺 = 1`. -/
lemma aseq_le_one (L : ℕ) : ∀ j, aseq 1 L j ≤ 1
  | 0 => le_rfl
  | 1 => le_rfl
  | j + 2 => by
      have hp := aseq_pos one_pos L (j + 1)
      simp only [aseq, one_mul]
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ ((L : ℝ) ^ 2)⁻¹ := by positivity
      linarith

/-- The block centre of a site of `Δ(y)`, `y ∈ 𝐁`, is `y`. -/
lemma bc_of_mem_blk {n : ℕ} [NeZero n] (S : Blocks.DomSeq n) {y x : Site n} (hy : y ∈ detB S)
    (hx : x ∈ Blk S (S.sc y) y) : bc S x = y := by
  obtain ⟨x0, -, rfl⟩ := Finset.mem_image.1 hy
  exact (fiber_eq S x0 x).2 (Finset.mem_filter.1 hx).2

/-- The norm by the normalised Hilbert–Schmidt norm: `‖Z‖ ≤ √N hs Z`. -/
lemma norm_le_sqrt_hs (Z : Mat) : ‖Z‖ ≤ Real.sqrt N * hs Z := opNorm_le_sqrt_mul_hs Z

variable [NeZero N]

set_option maxHeartbeats 3200000 in
/-- **`lem:walk-factor`(iii) at one site, in the frame of `ScalarHyp`.** -/
theorem factor_site {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {α₁ : ℝ}
    {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → GLN} {η : ℝ}
    {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ} (H : ScalarHyp T X α₁ W η ΩD δ)
    (h : Site (SequenceAverages.N0 T) → ℝ) {m1 m2 m3 : ℝ} (hm1p : 0 ≤ m1) (hm3p : 0 ≤ m3)
    {y y' x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y)
    (hm1 : ∀ μ, |h (x + unit _ μ) - h x| ≤ m1 ∧ |h (x - unit _ μ) - h x| ≤ m1)
    (hm2 : ∀ μ, |h (x + unit _ μ) + h (x - unit _ μ) - 2 * h x| ≤ m2)
    (hm3 : ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, |h x - h x'| ≤ m3)
    {lam : Site (SequenceAverages.N0 T) → Mat} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) (hbd : ∀ x', hs (lam x') ≤ Λ) :
    ‖((h x : ℝ) : ℂ) • DeltaS T.toDomSeq (cfgX X) W (Gp' T.toDomSeq (cfgX X) W ΩD lam) x -
        DeltaS T.toDomSeq (cfgX X) W (hmul h (Gp' T.toDomSeq (cfgX X) W ΩD lam)) x‖ ≤
      4 * (2 * m1 * (Real.sqrt N * (2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) *
          Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ * Real.exp (-(7 / 8 * δ * T.dF y y')) *
          ((T.L : ℝ) ^ (T.toDomSeq).sc y * Λ))) +
        m2 * (Real.sqrt N * (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * T.dF y y')) *
          ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * Λ)))) +
      ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y))⁻¹ * (m3 * (Real.sqrt N * ((2 * Real.sqrt N) * ((2 * Real.sqrt N) *
          (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * T.dF y y')) *
            ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * Λ)))))) := by
  set w := Gp' T.toDomSeq (cfgX X) W ΩD lam
  have hbcx : bc T.toDomSeq x = y := bc_of_mem_blk T.toDomSeq hy hx
  have hscx : (T.toDomSeq).sc x = (T.toDomSeq).sc y := by rw [← hbcx, sc_bc]
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hE : 0 ≤ Real.exp (-(7 / 8 * δ * T.dF y y')) := (Real.exp_pos _).le
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast (show 1 ≤ T.L by have := T.three_le_L; omega)
  -- the bounds of `G'λ` at `x` and in the block
  have hval := H.values hy hy' hx hΛ hsupp hbd
  have hgrad := fun ν => H.gradient hy hy' hx hΛ hsupp hbd ν
  have hbw := fun ν => H.Dbw_gradient hy hy' hx hΛ hsupp hbd ν
  have hCg : 0 ≤ Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ * Real.exp (-(7 / 8 * δ * T.dF y y')) *
      ((T.L : ℝ) ^ (T.toDomSeq).sc y * Λ) := (hs_nonneg _).trans (hgrad 0)
  have hK1 : (1 : ℝ) ≤ 2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) := by
    have h1 : (1 : ℝ) ≤ Real.exp (7 / 8 * δ * (T.L + 4)) := by
      rw [Real.one_le_exp_iff]
      have := H.hδ0
      positivity
    nlinarith
  refine DeltaS_comm_bound T.toDomSeq (cfgX X) W h w x hm1p hm3p (by positivity) hm1 hm2 (fun μ => ⟨?_, ?_⟩) ?_ ?_ ?_ ?_
  · refine (norm_le_sqrt_hs _).trans (mul_le_mul_of_nonneg_left ((hgrad μ).trans ?_) hsN)
    have : Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ * Real.exp (-(7 / 8 * δ * T.dF y y')) *
        ((T.L : ℝ) ^ (T.toDomSeq).sc y * Λ) ≤ 2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) *
        (Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ * Real.exp (-(7 / 8 * δ * T.dF y y')) *
        ((T.L : ℝ) ^ (T.toDomSeq).sc y * Λ)) := le_mul_of_one_le_left hCg hK1
    linarith
  · exact (norm_le_sqrt_hs _).trans (mul_le_mul_of_nonneg_left ((hbw μ).trans (le_of_eq (by ring))) hsN)
  · exact (norm_le_sqrt_hs _).trans (mul_le_mul_of_nonneg_left hval hsN)
  · intro o ho
    rw [hbcx] at ho ⊢
    obtain ⟨hlat, hjk, -⟩ := detB_facts T hy
    exact hm3 _ (phi_mem (S := T.toDomSeq) _ hjk hlat ho)
  · intro o ho
    rw [hbcx] at ho ⊢
    obtain ⟨hlat, hjk, -⟩ := detB_facts T hy
    have hφ := phi_mem (S := T.toDomSeq) _ hjk hlat ho
    refine (norm_le_sqrt_hs _).trans (mul_le_mul_of_nonneg_left ?_ hsN)
    refine ((H.hW y hy x hx _).2).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine ((H.hW y hy _ hφ _).1).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact H.values hy hy' hφ hΛ hsupp hbd
  · rw [hscx, abs_of_nonneg (mul_nonneg (aseq_pos one_pos _ _).le (by positivity))]
    exact mul_le_of_le_one_left (by positivity) (aseq_le_one _ _)

/-- The restriction of a form to the block of `z`. -/
def blkPart {n : ℕ} [NeZero n] (S : Blocks.DomSeq n) (z : Site n) (f : Site n → Mat) : Site n → Mat :=
  fun x' => if bc S x' = z then f x' else 0

lemma sum_blkPart {n : ℕ} [NeZero n] (S : Blocks.DomSeq n) (f : Site n → Mat) :
    ∑ z ∈ detB S, blkPart S z f = f := by
  classical
  funext x'
  rw [Finset.sum_apply]
  simp only [blkPart]
  rw [Finset.sum_ite_eq (detB S) (bc S x') (fun _ => f x')]
  exact if_pos (Finset.mem_image.2 ⟨x', Finset.mem_univ _, rfl⟩)

lemma blkPart_supp {n : ℕ} [NeZero n] (S : Blocks.DomSeq n) {z : Site n} (hz : z ∈ detB S) (f : Site n → Mat)
    (x' : Site n) (hx' : x' ∉ Blk S (S.sc z) z) : blkPart S z f x' = 0 := by
  simp only [blkPart]
  rw [if_neg]
  intro h
  apply hx'
  rw [← h]
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [sc_bc]; rfl⟩

/-- The commutator expression at a site is additive in the form. -/
def commE {n : ℕ} [NeZero n] (S : Blocks.DomSeq n) (U : Config N n) (W : Site n → Site n → GLN) (h : Site n → ℝ)
    (x : Site n) (v : Site n → Mat) : Mat :=
  ((h x : ℝ) : ℂ) • DeltaS S U W v x - DeltaS S U W (hmul h v) x

lemma commE_sum {n : ℕ} [NeZero n] (S : Blocks.DomSeq n) (U : Config N n) (W : Site n → Site n → GLN)
    (h : Site n → ℝ) (x : Site n) {ι : Type*} (s : Finset ι) (v : ι → Site n → Mat) :
    commE S U W h x (∑ i ∈ s, v i) = ∑ i ∈ s, commE S U W h x (v i) := by
  classical
  have hm : hmul h (∑ i ∈ s, v i) = ∑ i ∈ s, hmul h (v i) := by
    funext y; simp only [hmul, Finset.sum_apply, Finset.smul_sum]
  simp only [commE, hm, map_sum, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]

/-- The constant of `factor_site`. -/
def Kfac (T : SeqDom) (N : ℕ) (δ α₁ m1 m2 m3 : ℝ) (j : ℕ) : ℝ :=
  4 * (2 * m1 * (Real.sqrt N * (2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) *
      Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ * (T.L : ℝ) ^ j)) +
    m2 * (Real.sqrt N * (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (2 * j)))) +
  ((T.L : ℝ) ^ (2 * j))⁻¹ * (m3 * (Real.sqrt N * ((2 * Real.sqrt N) * ((2 * Real.sqrt N) *
      (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (2 * j))))))

set_option maxHeartbeats 3200000 in
/-- **`lem:walk-factor`(iii) at one site for every argument**, in the frame of `ScalarHyp`: the sum over the blocks of
the bounds of `factor_site`. -/
theorem factor_frame {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {α₁ : ℝ}
    {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → GLN} {η : ℝ}
    {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ} (H : ScalarHyp T X α₁ W η ΩD δ)
    (h : Site (SequenceAverages.N0 T) → ℝ) {m1 m2 m3 : ℝ} (hm1p : 0 ≤ m1) (hm3p : 0 ≤ m3)
    {y x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y)
    (hm1 : ∀ μ, |h (x + unit _ μ) - h x| ≤ m1 ∧ |h (x - unit _ μ) - h x| ≤ m1)
    (hm2 : ∀ μ, |h (x + unit _ μ) + h (x - unit _ μ) - 2 * h x| ≤ m2)
    (hm3 : ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, |h x - h x'| ≤ m3)
    (lam : Site (SequenceAverages.N0 T) → Mat) (Λ : Site (SequenceAverages.N0 T) → ℝ) (hΛ : ∀ z, 0 ≤ Λ z)
    (hbd : ∀ z ∈ detB T.toDomSeq, ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc z) z, hs (lam x') ≤ Λ z) :
    ‖commE T.toDomSeq (cfgX X) W h x (Gp' T.toDomSeq (cfgX X) W ΩD lam)‖ ≤
      ∑ z ∈ detB T.toDomSeq, Kfac T N δ α₁ m1 m2 m3 ((T.toDomSeq).sc y) *
        (Real.exp (-(7 / 8 * δ * T.dF y z)) * Λ z) := by
  conv_lhs => rw [← sum_blkPart T.toDomSeq lam, map_sum, commE_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  have hsupp := blkPart_supp T.toDomSeq hz lam
  have hbd' : ∀ x', hs (blkPart T.toDomSeq z lam x') ≤ Λ z := by
    intro x'
    simp only [blkPart]
    split_ifs with hb
    · refine hbd z hz x' ?_
      rw [← hb]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [sc_bc]; rfl⟩
    · simp only [hs, hs2, ntr, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero, mul_zero]
      simp [hΛ z]
  have h1 := factor_site H h hm1p hm3p hy hz hx hm1 hm2 hm3 (hΛ z) hsupp hbd'
  refine h1.trans (le_of_eq ?_)
  simp only [Kfac]
  ring

/-! ### The transfer to the given sequence at the configuration `𝐔` -/

/-- **(a)** Where the scales agree, the commutator expressions of the local and of the given sequence agree. -/
lemma commE_local {S : SeqDom} (D : LocalSpec S) (U : Config N (SequenceAverages.N0 S)) (h : Site (SequenceAverages.N0 S) → ℝ)
    {x : Site (SequenceAverages.N0 S)} (hsc : (D.toSeqDom).toDomSeq.sc x = S.toDomSeq.sc x)
    (w : Site (SequenceAverages.N0 S) → Mat) :
    commE S.toDomSeq U (Wf S U) h x w = commE (D.toSeqDom).toDomSeq U (Wf D.toSeqDom U) h x w := by
  exact congrArg₂ (fun a b => ((h x : ℝ) : ℂ) • a - b) (DeltaS_local_eq D U w hsc).symm
    (DeltaS_local_eq D U (hmul h w) hsc).symm

/-- **(b)** At a site of `Ω_D` the commutator expression depends only on `Π_DΔ'`. -/
lemma commE_piD {n : ℕ} [NeZero n] (S1 S2 : Blocks.DomSeq n) (U1 U2 : Config N n) (W1 W2 : Site n → Site n → GLN)
    (ΩD : Set (Site n)) (hD : piD ΩD * DeltaS S1 U1 W1 = piD ΩD * DeltaS S2 U2 W2) (h : Site n → ℝ) {x : Site n}
    (hx : x ∈ ΩD) (w : Site n → Mat) : commE S1 U1 W1 h x w = commE S2 U2 W2 h x w := by
  have e : ∀ f, DeltaS S1 U1 W1 f x = DeltaS S2 U2 W2 f x := fun f => by
    have := congrFun (LinearMap.congr_fun hD f) x
    simp only [Module.End.mul_apply, piD_apply, if_pos hx] at this
    exact this
  simp only [commE, e]

lemma hmul_AdL0 {S : SeqDom} (u : Site (SequenceAverages.N0 S) → GLN) (h : Site (SequenceAverages.N0 S) → ℝ)
    (w : Site (SequenceAverages.N0 S) → Mat) : hmul h (SFCov.AdL0 S u w) = SFCov.AdL0 S u (hmul h w) := by
  funext z; simp only [hmul, SFCov.AdL0_apply, Ad_smul]

/-- **(c)** The commutator expression is covariant where `Δ'_𝖺` is. -/
lemma commE_gauge {S : SeqDom} (U U' : Config N (SequenceAverages.N0 S)) (W W' : Site (SequenceAverages.N0 S) →
    Site (SequenceAverages.N0 S) → GLN) (u : Site (SequenceAverages.N0 S) → GLN)
    (hg : DeltaS S.toDomSeq U' W' * SFCov.AdL0 S u = SFCov.AdL0 S u * DeltaS S.toDomSeq U W)
    (h : Site (SequenceAverages.N0 S) → ℝ) (x : Site (SequenceAverages.N0 S)) (w : Site (SequenceAverages.N0 S) → Mat) :
    commE S.toDomSeq U' W' h x (SFCov.AdL0 S u w) = Ad (u x) (commE S.toDomSeq U W h x w) := by
  have e : ∀ f, DeltaS S.toDomSeq U' W' (SFCov.AdL0 S u f) = SFCov.AdL0 S u (DeltaS S.toDomSeq U W f) :=
    fun f => LinearMap.congr_fun hg f
  simp only [commE]
  rw [hmul_AdL0, e, e]
  simp only [SFCov.AdL0_apply, Ad_sub, Ad_smul]

set_option maxHeartbeats 1600000 in
/-- **The factor of the walks of the given sequence at `𝐔` is that of the local sequence at `V`**, conjugated by the
gauge transformation, at a site of the Dirichlet domain where the scales agree. -/
theorem factor_U {S : SeqDom} (D : LocalSpec S) (ΩD : Set (Site (SequenceAverages.N0 S)))
    (U V : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hGp : Gp' (D.toSeqDom).toDomSeq U (Wf D.toSeqDom U) ΩD =
      SFCov.AdL0 D.toSeqDom u * Gp' (D.toSeqDom).toDomSeq V (Wf D.toSeqDom V) ΩD *
        SFCov.AdL0 D.toSeqDom (fun x => (u x)⁻¹))
    (hDl : piD (N := N) (n := SequenceAverages.N0 D.toSeqDom) ΩD * DeltaS (D.toSeqDom).toDomSeq U (Wf D.toSeqDom U) =
      piD (N := N) (n := SequenceAverages.N0 D.toSeqDom) ΩD *
        DeltaS (D.toSeqDom).toDomSeq (V.gauge u) (Wf D.toSeqDom (V.gauge u)))
    (hDg : DeltaS (D.toSeqDom).toDomSeq (V.gauge u) (Wf D.toSeqDom (V.gauge u)) * SFCov.AdL0 D.toSeqDom u =
      SFCov.AdL0 D.toSeqDom u * DeltaS (D.toSeqDom).toDomSeq V (Wf D.toSeqDom V))
    (h : Site (SequenceAverages.N0 S) → ℝ) {x : Site (SequenceAverages.N0 S)}
    (hsc : (D.toSeqDom).toDomSeq.sc x = S.toDomSeq.sc x) (hxD : x ∈ ΩD) (μ : Site (SequenceAverages.N0 S) → Mat) :
    ‖commE S.toDomSeq U (Wf S U) h x (Gp' (D.toSeqDom).toDomSeq U (Wf D.toSeqDom U) ΩD (hmul h μ))‖ =
      ‖commE (D.toSeqDom).toDomSeq V (Wf D.toSeqDom V) h x
        (Gp' (D.toSeqDom).toDomSeq V (Wf D.toSeqDom V) ΩD (SFCov.AdL0 D.toSeqDom (fun x => (u x)⁻¹) (hmul h μ)))‖ := by
  have e1 := commE_local D U h hsc (Gp' (D.toSeqDom).toDomSeq U (Wf D.toSeqDom U) ΩD (hmul h μ))
  have e2 := commE_piD (D.toSeqDom).toDomSeq (D.toSeqDom).toDomSeq U (V.gauge u) (Wf D.toSeqDom U)
    (Wf D.toSeqDom (V.gauge u)) ΩD hDl h hxD (Gp' (D.toSeqDom).toDomSeq U (Wf D.toSeqDom U) ΩD (hmul h μ))
  have e3 : Gp' (D.toSeqDom).toDomSeq U (Wf D.toSeqDom U) ΩD (hmul h μ) =
      SFCov.AdL0 D.toSeqDom u (Gp' (D.toSeqDom).toDomSeq V (Wf D.toSeqDom V) ΩD
        (SFCov.AdL0 D.toSeqDom (fun x => (u x)⁻¹) (hmul h μ))) := by
    rw [hGp]; rfl
  have e4 := commE_gauge (S := D.toSeqDom) V (V.gauge u) (Wf D.toSeqDom V) (Wf D.toSeqDom (V.gauge u)) u hDg h x
    (Gp' (D.toSeqDom).toDomSeq V (Wf D.toSeqDom V) ΩD (SFCov.AdL0 D.toSeqDom (fun x => (u x)⁻¹) (hmul h μ)))
  have e5 := e1.trans (e2.trans ((congrArg (commE (D.toSeqDom).toDomSeq (V.gauge u) (Wf D.toSeqDom (V.gauge u)) h x)
    e3).trans e4))
  rw [e5]
  exact SupportCont.opNorm_Ad_unitary (hu x) _

/-- **The constants of `ScalarHyp` are nonnegative** (from the bounds at the argument `0`). -/
lemma consts_nonneg {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {α₁ : ℝ}
    {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → GLN} {η : ℝ}
    {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ} [NeZero N] (H : ScalarHyp T X α₁ W η ΩD δ) :
    0 ≤ Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) ∧ 0 ≤ Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ := by
  set y := bc T.toDomSeq 0
  have hy : y ∈ detB T.toDomSeq := Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
  have hx : (0 : Site (SequenceAverages.N0 T)) ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [sc_bc]; rfl⟩
  have hs0 : ∀ x' : Site (SequenceAverages.N0 T), hs ((0 : Site (SequenceAverages.N0 T) → Mat) x') ≤ 1 := fun x' => by
    simp [hs, hs2, ntr]
  have h1 := H.values hy hy hx one_pos.le (fun _ _ => rfl) hs0
  have h2 := H.gradient hy hy hx one_pos.le (fun _ _ => rfl) hs0 0
  have hE := Real.exp_pos (-(7 / 8 * δ * T.dF y y))
  have hL : (0 : ℝ) < (T.L : ℝ) ^ (T.toDomSeq).sc y := by
    have : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
    positivity
  have hL2 : (0 : ℝ) < (T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) := by
    have : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
    positivity
  have a1 := (hs_nonneg _).trans h1
  have a2 := (hs_nonneg _).trans h2
  constructor
  · by_contra hc; push_neg at hc
    have : Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * T.dF y y)) *
        ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * 1) < 0 := by
      have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc hE) (by positivity :
        (0 : ℝ) < (T.L : ℝ) ^ (2 * (T.toDomSeq).sc y) * 1)
      exact this
    linarith
  · by_contra hc; push_neg at hc
    have : Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ * Real.exp (-(7 / 8 * δ * T.dF y y)) *
        ((T.L : ℝ) ^ (T.toDomSeq).sc y * 1) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc hE) (by positivity)
    linarith

set_option maxHeartbeats 3200000 in
/-- **`G'λ` at a site for every argument**, in the frame of `ScalarHyp`: the sum over the blocks of the bounds `values`. -/
theorem values_frame {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Mat} {α₁ : ℝ}
    {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → GLN} {η : ℝ}
    {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ} (H : ScalarHyp T X α₁ W η ΩD δ)
    {y x : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y)
    (lam : Site (SequenceAverages.N0 T) → Mat) (Λ : Site (SequenceAverages.N0 T) → ℝ) (hΛ : ∀ z, 0 ≤ Λ z)
    (hbd : ∀ z ∈ detB T.toDomSeq, ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc z) z, hs (lam x') ≤ Λ z) :
    ‖Gp' T.toDomSeq (cfgX X) W ΩD lam x‖ ≤
      ∑ z ∈ detB T.toDomSeq, (Real.sqrt N * (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
        (T.L : ℝ) ^ (2 * (T.toDomSeq).sc y))) * (Real.exp (-(7 / 8 * δ * T.dF y z)) * Λ z) := by
  have e : Gp' T.toDomSeq (cfgX X) W ΩD lam x =
      ∑ z ∈ detB T.toDomSeq, Gp' T.toDomSeq (cfgX X) W ΩD (blkPart T.toDomSeq z lam) x := by
    conv_lhs => rw [← sum_blkPart T.toDomSeq lam, map_sum]
    exact Finset.sum_apply _ _ _
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  have hsupp := blkPart_supp T.toDomSeq hz lam
  have hbd' : ∀ x', hs (blkPart T.toDomSeq z lam x') ≤ Λ z := by
    intro x'
    simp only [blkPart]
    split_ifs with hb
    · refine hbd z hz x' ?_
      rw [← hb]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [sc_bc]; rfl⟩
    · simp [hs, hs2, ntr, hΛ z]
  have h1 := H.values hy hz hx (hΛ z) hsupp hbd'
  refine (norm_le_sqrt_hs _).trans ((mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
  ring

end WalkLocal
end CoreLean

end
