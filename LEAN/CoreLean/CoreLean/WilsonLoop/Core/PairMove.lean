module

public import CoreLean.CloseTransports
public import CoreLean.CubeBall
public import CoreLean.LAPermDirect2
public import CoreLean.SA2d
public import CoreLean.SA2g
public import CoreLean.SS4e
public import CoreLean.SecondEntry25
public import CoreLean.WilsonLoop.Core.FinerField
public import CoreLean.WilsonLoop.GaugeGroup.LieProduct

/-!
# A term of a finer scale at the moved pairs over a general pair

`prop:finer-explicit` (Core, `BALABAN_CORE.tex`). A pair `(𝐔, 𝐉)` with `𝐔 = e^{ia₀A'}U` and `𝐉 = D^*_UK + D_Uψ + p`, whose
forms are bounded in the unit `a_n` with the gauge field `U`, is moved by a form `𝐀`. In a gauge in which `U = e^{ia₀A}` the
moved pair is the pair of a quintuple with small numbers, so a term at a scale `j < n` changes by the square of the scales.

The term is known to be invariant at real pairs only (F615). The pair is therefore placed in the family of the pairs over the
lines `𝓗₁ + z𝓗₂` through the Hermitian parts of the forms `A'`, `K`, `ψ`, `p`: they are real at real `z`, and `z = i` is the pair.

* `BaseNums`: the numbers of the forms of the base; `BaseFam`: a family of forms which joins the base to real forms.
* `liftQuint`, `BaseNums.num`: the quintuple of the moved pair in the gauge `v`, and its numbers.
* `PairFam`: a function which is holomorphic and bounded along the family; `PairFam.norm_sub_le`: `prop:finer-explicit`.
-/

@[expose] public section

open Set Filter NormedSpace
open scoped Matrix.Norms.L2Operator NNReal Topology Matrix

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational PairConcrete
  LatticePaths GaugeGroup RelativeAverage

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput} {X : Set (Tor (ellT S.L S.mT))} {j n : ℕ}
  {β : ℝ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-! ### The base and the line through the Hermitian parts of its forms -/

/-- The forms `(A', K, ψ, p)` of a pair. -/
structure BaseForms (N : ℕ) (S : SeqDom) where
  A : Form1 N (SequenceAverages.N0 S)
  K : Form2 N (SequenceAverages.N0 S)
  ψ : Form0 N (SequenceAverages.N0 S)
  p : Form1 N (SequenceAverages.N0 S)
  /-- The form of the base `W = e^{ia₀𝐒}U` of the pair (Core, `def:evaluation-pairs`, `def:chain-base`). -/
  base : Form1 N (SequenceAverages.N0 S) := 0

/-- The configuration `e^{ia₀A'}U` of the pair. -/
def BaseForms.cfg (P : BaseForms N S) (U : Config N (SequenceAverages.N0 S)) : Config N (SequenceAverages.N0 S) :=
  expMul (aC S) P.A U

/-- The second entry `D^*_UK + D_Uψ + p` of the pair. -/
def BaseForms.second (P : BaseForms N S) (U : Config N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) :=
  fun μ x => Ds2 (aC S) U P.K μ x + D0 (aC S) U P.ψ μ x + P.p μ x

/-- **The moved pair** `eq:moved-pair` over a pair, with the function `ψ' = 0`. -/
def pairMove (hG : G.LieInput) (q : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (H : Form1 N (SequenceAverages.N0 S)) : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) :=
  (expMul (aC S) H q.1, movedSecond S hG q.1 q.2 H 0)

/-- The line `M₁ + zM₂` through the Hermitian parts of a matrix. -/
def matLine (M : Mat) (z : ℂ) : Mat := (1 / 2 : ℂ) • (M + Mᴴ) + z • ((-Complex.I / 2) • (M - Mᴴ))

omit [NeZero N] in
lemma matLine_sub (M M' : Mat) (z : ℂ) : matLine (M - M') z = matLine M z - matLine M' z := by
  simp only [matLine, Matrix.conjTranspose_sub, smul_sub, smul_add]; abel

omit [NeZero N] in
lemma matLine_neg (M : Mat) (z : ℂ) : matLine (-M) z = -matLine M z := by
  simp only [matLine, Matrix.conjTranspose_neg, smul_sub, smul_add, smul_neg]; abel

omit [NeZero N] in
lemma matLine_realSmul (c : ℝ) (M : Mat) (z : ℂ) : matLine ((c : ℂ) • M) z = (c : ℂ) • matLine M z := by
  have h : star (c : ℂ) = c := Complex.conj_ofReal c
  simp only [matLine, Matrix.conjTranspose_smul, h, smul_sub, smul_add, smul_comm _ (c : ℂ)]

lemma matLine_Ad {u : GLN} (hu : u ∈ G.carrier) (M : Mat) (z : ℂ) : matLine (Ad u M) z = Ad u (matLine M z) := by
  simp only [matLine, SmallFieldDecay.Ad_conjTranspose (G.unitary u hu), Ad_add, Ad_sub, Ad_smul]

lemma norm_matLine_le (M : Mat) {z : ℂ} (hz : ‖z‖ ≤ 2) : ‖matLine M z‖ ≤ 3 * ‖M‖ := by
  have h0 : ‖Mᴴ‖ = ‖M‖ := Matrix.l2_opNorm_conjTranspose M
  have h1 : ‖(1 / 2 : ℂ) • (M + Mᴴ)‖ ≤ ‖M‖ := by
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have := norm_add_le M Mᴴ
    linarith only [this, h0]
  have h2 : ‖(-Complex.I / 2) • (M - Mᴴ)‖ ≤ ‖M‖ := by
    rw [norm_smul, show ‖(-Complex.I / 2 : ℂ)‖ = 1 / 2 by simp]
    have := norm_sub_le M Mᴴ
    linarith only [this, h0]
  have h3 : ‖z • ((-Complex.I / 2) • (M - Mᴴ))‖ ≤ 2 * ‖M‖ := by
    rw [norm_smul]; exact mul_le_mul hz h2 (norm_nonneg _) (by norm_num)
  exact (norm_add_le _ _).trans (by linarith only [h1, h3])

omit [NeZero N] in
lemma matLine_mem (hG : G.LieInput) {M : Mat} (hM : M ∈ G.lieC) (z : ℂ) : matLine M z ∈ G.lieC := by
  obtain ⟨p1, p2, -⟩ := GaugeGroup.lieC_parts hG hM
  exact (G.lieCSubmodule hG).add_mem (G.lie_subset_lieC p1) ((G.lieCSubmodule hG).smul_mem z (G.lie_subset_lieC p2))

omit [NeZero N] in
lemma matLine_I (hG : G.LieInput) {M : Mat} (hM : M ∈ G.lieC) : matLine M Complex.I = M :=
  (GaugeGroup.lieC_parts hG hM).2.2.symm

/-- The forms of the base on the line. -/
def BaseForms.line (P : BaseForms N S) (z : ℂ) : BaseForms N S where
  A := fun μ x => matLine (P.A μ x) z
  K := fun μ ν x => matLine (P.K μ ν x) z
  ψ := fun x => matLine (P.ψ x) z
  p := fun μ x => matLine (P.p μ x) z
  base := P.base

/-- **The numbers of the forms of the base** on `X` at the scale `n`, with the gauge field `U` (`eq:finer-explicit-pair` and the
five numbers of `eq:local-divergence-size`), are at most `t`. -/
structure BaseNums (G : GaugeGroup N) (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (n : ℕ) (β t : ℝ)
    (U : Config N (SequenceAverages.N0 S)) (P : BaseForms N S) : Prop where
  A_mem : ∀ μ x, P.A μ x ∈ G.lieC
  K_mem : ∀ μ ν x, P.K μ ν x ∈ G.lieC
  ψ_mem : ∀ x, P.ψ x ∈ G.lieC
  p_mem : ∀ μ x, P.p μ x ∈ G.lieC
  skew : ∀ μ ν x, P.K ν μ x = -P.K μ ν x
  nonneg : 0 ≤ t
  A_sup : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, sp S.L S.k n * ‖P.A μ x‖ ≤ t
  A_grad : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → sp S.L S.k n ^ 2 * ‖Transports.gradU (aC S) U P.A (μ, ν) x‖ ≤ t
  K_sup : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → sp S.L S.k n ^ 2 * ‖P.K μ ν x‖ ≤ t
  K_holder : ∀ μ ν x x' γ, μ ≠ ν → pairBox S (squareOffsets μ ν) (squareOffsets_nonempty μ ν) x x' ⊆ X → x ≠ x' →
    Blocks.d1 x x' ≤ S.L ^ n → Transports.IsShortest x x' γ → sp S.L S.k n ^ 2 *
      (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ (-β) * ‖Ad (U.hol γ) (P.K μ ν x') - P.K μ ν x‖) ≤ t
  ψ_sup : ∀ x ∈ fineSet S X, sp S.L S.k n ^ 2 * ‖P.ψ x‖ ≤ t
  ψ_holder : ∀ x x' γ, pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X → x ≠ x' → Blocks.d1 x x' ≤ S.L ^ n →
    Transports.IsShortest x x' γ → sp S.L S.k n ^ 2 *
      (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ (-β) * ‖Ad (U.hol γ) (P.ψ x') - P.ψ x‖) ≤ t
  p_sup : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → sp S.L S.k n ^ 3 * ‖P.p μ x‖ ≤ t

variable {U : Config N (SequenceAverages.N0 S)} {P : BaseForms N S} {t : ℝ}

/-- **Along the line the numbers are at most three times those of the base.** -/
theorem BaseNums.line (hG : G.LieInput) (h : BaseNums G S X n β t U P) (hU : ∀ μ x, U μ x ∈ G.carrier) {z : ℂ}
    (hz : ‖z‖ ≤ 2) : BaseNums G S X n β (3 * t) U (P.line z) := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have key : ∀ {c : ℝ} (_ : 0 ≤ c) (M : Mat), c * ‖M‖ ≤ t → c * ‖matLine M z‖ ≤ 3 * t := fun hc M hM => by
    have := mul_le_mul_of_nonneg_left (norm_matLine_le M hz) hc
    linarith only [this, hM]
  have hhol : ∀ γ : List (Bond (SequenceAverages.N0 S)), U.hol γ ∈ G.carrier := fun γ =>
    WalkFamilies.hol_mem_G G fun t _ => WalkFamilies.val_mem_G G hU t
  have hd : ∀ x x' : Fine, 0 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ (-β) := fun x x' => by positivity
  refine ⟨fun μ x => matLine_mem hG (h.A_mem μ x) z, fun μ ν x => matLine_mem hG (h.K_mem μ ν x) z,
    fun x => matLine_mem hG (h.ψ_mem x) z, fun μ x => matLine_mem hG (h.p_mem μ x) z, fun μ ν x => ?_,
    by linarith only [h.nonneg], fun μ x hx => key hsp.le _ (h.A_sup μ x hx), fun μ ν x hx => ?_,
    fun μ ν x hμν hx => key (by positivity) _ (h.K_sup μ ν x hμν hx), fun μ ν x x' γ hμν hb hne hdd hγ => ?_,
    fun x hx => key (by positivity) _ (h.ψ_sup x hx), fun x x' γ hb hne hdd hγ => ?_,
    fun μ x hx => key (by positivity) _ (h.p_sup μ x hx)⟩
  · show matLine (P.K ν μ x) z = -matLine (P.K μ ν x) z
    rw [h.skew μ ν x, matLine_neg]
  · have e : Transports.gradU (aC S) U (P.line z).A (μ, ν) x = matLine (Transports.gradU (aC S) U P.A (μ, ν) x) z := by
      show (aC S)⁻¹ • (Ad (U μ x) (matLine (P.A ν (x + unit _ μ)) z) - matLine (P.A ν x) z) =
        matLine ((aC S)⁻¹ • (Ad (U μ x) (P.A ν (x + unit _ μ)) - P.A ν x)) z
      have ec : (aC S)⁻¹ = (((a0 S)⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv _).symm
      rw [ec, matLine_realSmul, matLine_sub, matLine_Ad (hU μ x)]
    rw [e]; exact key (by positivity) _ (h.A_grad μ ν x hx)
  · have e : Ad (U.hol γ) ((P.line z).K μ ν x') - (P.line z).K μ ν x = matLine (Ad (U.hol γ) (P.K μ ν x') - P.K μ ν x) z := by
      rw [matLine_sub, matLine_Ad (hhol γ)]; rfl
    rw [e, ← mul_assoc]
    refine key (mul_nonneg (by positivity) (hd x x')) _ ?_
    rw [mul_assoc]; exact h.K_holder μ ν x x' γ hμν hb hne hdd hγ
  · have e : Ad (U.hol γ) ((P.line z).ψ x') - (P.line z).ψ x = matLine (Ad (U.hol γ) (P.ψ x') - P.ψ x) z := by
      rw [matLine_sub, matLine_Ad (hhol γ)]; rfl
    rw [e, ← mul_assoc]
    refine key (mul_nonneg (by positivity) (hd x x')) _ ?_
    rw [mul_assoc]; exact h.ψ_holder x x' γ hb hne hdd hγ

/-! ### The quintuple of the moved pair in the gauge of a cube -/

open Classical in
/-- The form `𝐁` with `e^{ia₀𝐁} = e^{ia₀Ad_vA'}e^{ia₀A₀}` on the bonds of `X`. -/
def liftB (X : Set (Tor (ellT S.L S.mT))) (v : Site (SequenceAverages.N0 S) → GLN) (A₀ A' : Form1 N (SequenceAverages.N0 S)) :
    Form1 N (SequenceAverages.N0 S) := fun ν x =>
  if x ∈ bondsOf (fineSet S X) ν then (aC S)⁻¹ • psi (aC S • Ad (v x) (A' ν x)) (aC S • A₀ ν x) else 0

/-- The last form: `Ad_vp` with the changes of `D^*` and `D` from the gauge field `U^v` to the trivial one and to the base. -/
def liftp (X : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (v : Site (SequenceAverages.N0 S) → GLN)
    (A₀ : Form1 N (SequenceAverages.N0 S)) (P : BaseForms N S) : Form1 N (SequenceAverages.N0 S) := fun μ x =>
  Ad (v x) (P.p μ x) + (Ds2 (aC S) (U.gauge v) (AdF2 v P.K) μ x - Ds2 (aC S) 1 (AdF2 v P.K) μ x) +
    (D0 (aC S) (U.gauge v) (AdF0 v P.ψ) μ x - D0 (aC S) (expMul (aC S) (liftB X v A₀ P.A) 1) (AdF0 v P.ψ) μ x)

/-- **The quintuple of the moved pair** in the gauge `v`. -/
def liftQuint (X : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (v : Site (SequenceAverages.N0 S) → GLN)
    (A₀ : Form1 N (SequenceAverages.N0 S)) (P : BaseForms N S) (H : Form1 N (SequenceAverages.N0 S)) :
    Quint N (SequenceAverages.N0 S) :=
  ⟨AdF1 v H, liftB X v A₀ P.A, AdF2 v P.K, AdF0 v P.ψ, liftp X U v A₀ P⟩

variable {v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A₀ : Form1 N (SequenceAverages.N0 S)} {tA : ℝ}

/-- The two arguments of the product on the bonds of `X`. -/
lemma BaseNums.args (h : BaseNums G S X n β t U P) (hv : GaugeOn G S X n tA U v A₀) (ht : t ≤ 1 / 256) (htA : tA ≤ 1 / 256)
    {ν : Fin 4} {x : Fine} (hx : x ∈ bondsOf (fineSet S X) ν) :
    ‖aC S • Ad (v x) (P.A ν x)‖ ≤ 1 / 256 ∧ ‖aC S • A₀ ν x‖ ≤ 1 / 256 := by
  have hL : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_Lj
  have ha := a0_pos S
  have key : ∀ (M : Mat) {c : ℝ}, sp S.L S.k n * ‖M‖ ≤ c → c ≤ 1 / 256 → ‖aC S • M‖ ≤ 1 / 256 := fun M c h1 h2 => by
    rw [norm_aC_smul]
    rw [sp_eq] at h1
    have h3 : a0 S * ‖M‖ * 1 ≤ a0 S * ‖M‖ * (S.L : ℝ) ^ n := mul_le_mul_of_nonneg_left hL (by positivity)
    linarith only [h1, h2, h3]
  refine ⟨key _ ?_ ht, key _ (hv.sup ν x hx) htA⟩
  rw [SmallPlaquettes.norm_Ad_unitary G (hv.hv x)]; exact h.A_sup ν x hx

theorem liftB_mem (hG : G.LieInput) (h : BaseNums G S X n β t U P) (hv : GaugeOn G S X n tA U v A₀) (ht : t ≤ 1 / 256)
    (htA : tA ≤ 1 / 256) (ν : Fin 4) (x : Fine) : liftB X v A₀ P.A ν x ∈ G.lieC := by
  unfold liftB
  split_ifs with hx
  · obtain ⟨h1, h2⟩ := h.args hv ht htA hx
    have hAd := GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (GaugeGroup.carrier_le_lieCStabilizer (hv.hv x)) (h.A_mem ν x)
    exact (G.lieCSubmodule hG).smul_mem _ (psi_mem hG ((G.lieCSubmodule hG).smul_mem _ hAd)
      ((G.lieCSubmodule hG).smul_mem _ (GaugeGroup.lie_subset_lieC (hv.hA ν x))) (by linarith only [h1, h2]))
  · exact (G.lieCSubmodule hG).zero_mem

/-- On the bonds of `X` the base of the quintuple is the transform of `e^{ia₀A'}U`. -/
theorem expMul_liftB (h : BaseNums G S X n β t U P) (hv : GaugeOn G S X n tA U v A₀) (ht : t ≤ 1 / 256) (htA : tA ≤ 1 / 256)
    {ν : Fin 4} {x : Fine} (hx : x ∈ bondsOf (fineSet S X) ν) :
    expMul (aC S) (liftB X v A₀ P.A) 1 ν x = (P.cfg U).gauge v ν x := by
  have hac : aC S ≠ 0 := by
    have : ((a0 S : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (a0_pos S).ne'
    exact this
  obtain ⟨h1, h2⟩ := h.args hv ht htA hx
  have e1 : (P.cfg U).gauge v = expMul (aC S) (AdF1 v P.A) (U.gauge v) := (DirectAction.expMul_gauge' (aC S) U P.A v).symm
  rw [e1, expMul_aC, expMul_aC, hv.eq ν x hx, liftB, ite_eq_left hx, smul_inv_smul₀ hac]
  show expU _ * 1 = expU (Complex.I • aC S • Ad (v x) (P.A ν x)) * _
  rw [mul_one, LatticeKappa.expU_mul_expU]
  exact (add_le_add h1 h2).trans_lt (by have := log_two_gt_eighth; linarith only [this])

theorem liftQuint_cfg (h : BaseNums G S X n β t U P) (hv : GaugeOn G S X n tA U v A₀) (ht : t ≤ 1 / 256) (htA : tA ≤ 1 / 256)
    (H : Form1 N (SequenceAverages.N0 S)) {ν : Fin 4} {x : Fine} (hx : x ∈ bondsOf (fineSet S X) ν) :
    (liftQuint X U v A₀ P H).cfg (aC S) ν x = (pairMove hG (P.cfg U, P.second U) H).1.gauge v ν x := by
  have e1 : (expMul (aC S) H (P.cfg U)).gauge v = expMul (aC S) (AdF1 v H) ((P.cfg U).gauge v) :=
    (DirectAction.expMul_gauge' (aC S) (P.cfg U) H v).symm
  show expU _ * expMul (aC S) (liftB X v A₀ P.A) 1 ν x = (expMul (aC S) H (P.cfg U)).gauge v ν x
  rw [e1, expMul_liftB h hv ht htA hx]; rfl

theorem liftQuint_second (h : BaseNums G S X n β t U P) (hv : GaugeOn G S X n tA U v A₀) (ht : t ≤ 1 / 256) (htA : tA ≤ 1 / 256)
    (H : Form1 N (SequenceAverages.N0 S)) {μ : Fin 4} {x : Fine} (hx : IsInteriorBond S (fineSet S X) μ x) :
    (liftQuint X U v A₀ P H).second (aC S) hG μ x = Ad (v x) ((pairMove hG (P.cfg U, P.second U) H).2 μ x) := by
  have e1 : current (aC S) hG ((liftQuint X U v A₀ P H).cfg (aC S)) μ x =
      Ad (v x) (current (aC S) hG (expMul (aC S) H (P.cfg U)) μ x) := by
    rw [current_congr_interior hG (fun ν y hy => liftQuint_cfg (hG := hG) h hv ht htA H hy) hx,
      current_gauge_of_mem_carrier (aC S) hG _ hv.hv]
    rfl
  have e2 : current (aC S) hG ((liftQuint X U v A₀ P H).base (aC S)) μ x = Ad (v x) (current (aC S) hG (P.cfg U) μ x) := by
    show current (aC S) hG (expMul (aC S) (liftB X v A₀ P.A) 1) μ x = _
    rw [current_congr_interior hG (fun ν y hy => expMul_liftB h hv ht htA hy) hx, current_gauge_of_mem_carrier (aC S) hG _ hv.hv]
    rfl
  have e3 : Ds2 (aC S) (U.gauge v) (AdF2 v P.K) μ x = Ad (v x) (Ds2 (aC S) U P.K μ x) := by rw [Ds2_gauge]; rfl
  have e4 : D0 (aC S) (U.gauge v) (AdF0 v P.ψ) μ x = Ad (v x) (D0 (aC S) U P.ψ μ x) := by rw [D0_gauge]; rfl
  have e5 : D0 (aC S) (P.cfg U) (0 : Form0 N (SequenceAverages.N0 S)) μ x = 0 := by simp [D0, Dfw, Ad]
  have e6 : (pairMove hG (P.cfg U, P.second U) H).2 μ x = Ds2 (aC S) U P.K μ x + D0 (aC S) U P.ψ μ x + P.p μ x +
      (current (aC S) hG (expMul (aC S) H (P.cfg U)) μ x - current (aC S) hG (P.cfg U) μ x) := by
    show P.second U μ x + Ds2 (aC S) (P.cfg U) (D1 (aC S) (P.cfg U) H) μ x + D0 (aC S) (P.cfg U) 0 μ x + Fcur S hG (P.cfg U) H μ x = _
    rw [e5, Fcur, BaseForms.second]; abel
  rw [e6]
  simp only [Ad_add, Ad_sub]
  rw [← e1, ← e2, ← e3, ← e4]
  show liftp X U v A₀ P μ x + Ds2 (aC S) 1 (AdF2 v P.K) μ x + _ - _ +
    D0 (aC S) (expMul (aC S) (liftB X v A₀ P.A) 1) (AdF0 v P.ψ) μ x = _
  rw [liftp]; abel

/-! ### The numbers of the quintuple -/

lemma cast_a0_ne : aC S ≠ 0 := by
  have : ((a0 S : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (a0_pos S).ne'
  exact this

lemma norm_aC_inv_smul (M : Mat) : ‖(aC S)⁻¹ • M‖ = (a0 S)⁻¹ * ‖M‖ := by
  rw [norm_smul, norm_inv]
  show ‖((a0 S : ℝ) : ℂ)‖⁻¹ * _ = _
  rw [Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]

/-- The Hölder number of `Ad_vf` at the trivial gauge field, from the covariant one of `f` and its supremum. -/
theorem GaugeOn.holderF (hv : GaugeOn G S X n tA U v A₀) (hn : n ≤ S.k) (hβ1 : β ≤ 1) {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty)
    (h0 : (0 : Fin 4 → ℤ) ∈ O) {f : Site (SequenceAverages.N0 S) → Mat} {T : ℝ} (hT : t + 6 * tA * t ≤ T)
    (hsup : ∀ x x', pairBox S O hO x x' ⊆ X → Blocks.d1 x x' ≤ S.L ^ n → sp S.L S.k n ^ 2 * ‖f x'‖ ≤ t)
    (hhol : ∀ x x' γ, pairBox S O hO x x' ⊆ X → x ≠ x' → Blocks.d1 x x' ≤ S.L ^ n → Transports.IsShortest x x' γ →
      sp S.L S.k n ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ (-β) * ‖Ad (U.hol γ) (f x') - f x‖) ≤ t) :
    HolderF S X n β O hO (fun x => Ad (v x) (f x)) (T / sp S.L S.k n ^ 2) := fun x x' hbox hne hd => by
  have hs2 : 0 < sp S.L S.k n ^ 2 := pow_pos (Lattices.sp_pos (k := S.k) S.Lpos n) 2
  have hL0 : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  have htA := hv.nonneg
  obtain ⟨γ, hγ⟩ := Transports.exists_shortest x x'
  set τ : ℝ := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n with hτ
  have hd0 : (0 : ℝ) < (Blocks.d1 x x' : ℝ) := by exact_mod_cast Transports.d1_pos hne
  have hτ0 : 0 < τ := div_pos hd0 hL0
  have hτβ : τ ≤ τ ^ β := by
    have := Real.rpow_le_rpow_of_exponent_ge hτ0 ((div_le_one hL0).2 (by exact_mod_cast hd)) hβ1
    rwa [Real.rpow_one] at this
  have hs := (le_div_iff₀' hs2).2 (hsup x x' hbox hd)
  have ht0 : 0 ≤ t / sp S.L S.k n ^ 2 := (norm_nonneg _).trans hs
  have c1 : ‖Ad (U.hol γ) (f x') - f x‖ ≤ t / sp S.L S.k n ^ 2 * τ ^ β := by
    have h1 := (le_div_iff₀' hs2).2 (hhol x x' γ hbox hne hd hγ)
    rwa [Real.rpow_neg hτ0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hτ0 _), mul_comm] at h1
  have c2 := hv.norm_sub_le hn hO h0 hbox hd hγ f
  have c3 : (Blocks.d1 x x' : ℝ) * (6 * (tA / (S.L : ℝ) ^ n) * ‖f x'‖) ≤ 6 * tA * (t / sp S.L S.k n ^ 2) * τ ^ β := by
    have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 6 * tA * τ by positivity)
    have h2 := mul_le_mul_of_nonneg_left hτβ (show 0 ≤ 6 * tA * (t / sp S.L S.k n ^ 2) by positivity)
    calc (Blocks.d1 x x' : ℝ) * (6 * (tA / (S.L : ℝ) ^ n) * ‖f x'‖) = 6 * tA * τ * ‖f x'‖ := by rw [hτ]; ring
      _ ≤ 6 * tA * (t / sp S.L S.k n ^ 2) * τ := h1.trans_eq (by ring)
      _ ≤ _ := h2
  refine (c2.trans (add_le_add c1 c3)).trans ?_
  have h4 : t / sp S.L S.k n ^ 2 * τ ^ β + 6 * tA * (t / sp S.L S.k n ^ 2) * τ ^ β = (t + 6 * tA * t) / sp S.L S.k n ^ 2 * τ ^ β := by
    ring
  rw [h4]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hT hs2.le) (by positivity)

/-- The first differences of `Ad_vA'`. -/
theorem BaseNums.dF_le (h : BaseNums G S X n β t U P) (hv : GaugeOn G S X n tA U v A₀) {μ ν : Fin 4} {x : Fine}
    (hx : PlaqIn (fineSet S X) μ ν x) : sp S.L S.k n ^ 2 * ‖dF S (AdF1 v P.A) μ ν x‖ ≤ t + 6 * tA * t := by
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have hL0 : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  have htA := hv.nonneg
  have e : dF S (AdF1 v P.A) μ ν x = Ad (v x) (Transports.gradU (aC S) U P.A (μ, ν) x) -
      (aC S)⁻¹ • (Ad (U.gauge v μ x) (AdF1 v P.A ν (x + unit _ μ)) - AdF1 v P.A ν (x + unit _ μ)) := by
    have h1 : (aC S)⁻¹ • (Ad (U.gauge v μ x) (AdF1 v P.A ν (x + unit _ μ)) - AdF1 v P.A ν x) =
        Ad (v x) (Transports.gradU (aC S) U P.A (μ, ν) x) := congrFun (Dfw_gauge (aC S) U v μ (P.A ν)) x
    rw [← h1, dF, ← smul_sub]; congr 1; abel
  have h2 : ‖(aC S)⁻¹ • (Ad (U.gauge v μ x) (AdF1 v P.A ν (x + unit _ μ)) - AdF1 v P.A ν (x + unit _ μ))‖ ≤
      6 * tA * t / sp S.L S.k n ^ 2 := by
    rw [norm_aC_inv_smul]
    have h3 := hv.norm_Ad_sub_le (μ := μ) (x := x) ⟨hx.1, hx.2.1⟩ (AdF1 v P.A ν (x + unit _ μ))
    have h4 : ‖AdF1 v P.A ν (x + unit _ μ)‖ ≤ t / sp S.L S.k n := by
      show ‖Ad (v (x + unit _ μ)) (P.A ν (x + unit _ μ))‖ ≤ _
      rw [SmallPlaquettes.norm_Ad_unitary G (hv.hv _)]
      exact (le_div_iff₀' hsp).2 (h.A_sup ν _ ⟨hx.2.1, hx.2.2.2⟩)
    refine (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) (inv_nonneg.2 ha.le)).trans_eq ?_
    rw [sp_eq]; field_simp
  rw [e]
  have h5 := mul_le_mul_of_nonneg_left (_root_.norm_sub_le (Ad (v x) (Transports.gradU (aC S) U P.A (μ, ν) x))
    ((aC S)⁻¹ • (Ad (U.gauge v μ x) (AdF1 v P.A ν (x + unit _ μ)) - AdF1 v P.A ν (x + unit _ μ)))) (sq_nonneg (sp S.L S.k n))
  rw [SmallPlaquettes.norm_Ad_unitary G (hv.hv _), mul_add] at h5
  have h6 := h.A_grad μ ν x hx
  have h7 := (le_div_iff₀' (pow_pos hsp 2)).1 h2
  linarith only [h5, h6, h7]

/-- `‖Ψ(X', Y') - Ψ(X, Y)‖ ≤ 2(‖X' - X‖ + ‖Y' - Y‖)` for matrices of norms at most `1/256`. -/
lemma norm_psi_sub_psi_le {X₁ Y₁ X₂ Y₂ : Mat} (h1 : ‖X₁‖ ≤ 1 / 256) (h2 : ‖Y₁‖ ≤ 1 / 256) (h3 : ‖X₂‖ ≤ 1 / 256)
    (h4 : ‖Y₂‖ ≤ 1 / 256) : ‖psi X₂ Y₂ - psi X₁ Y₁‖ ≤ 2 * (‖X₂ - X₁‖ + ‖Y₂ - Y₁‖) := by
  have h32 : (1 / 256 : ℝ) ≤ 1 / 32 := by norm_num
  have h := psi_lipschitz (h1.trans h32) (h2.trans h32) (h3.trans h32) (h4.trans h32)
  have k1 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (X₂ - X₁))
  have k2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (Y₂ - Y₁))
  have e : psi X₂ Y₂ - psi X₁ Y₁ = (psi X₂ Y₂ - psi X₁ Y₁ - (X₂ - X₁) - (Y₂ - Y₁)) + ((X₂ - X₁) + (Y₂ - Y₁)) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have k3 := norm_add_le (X₂ - X₁) (Y₂ - Y₁)
  linarith only [h, k1, k2, k3]

/-- **The numbers of the last form.** -/
theorem BaseNums.liftp_le (h : BaseNums G S X n β t U P) (hv : GaugeOn G S X n tA U v A₀) (ht : t ≤ 1 / 256) (htA : tA ≤ 1 / 256)
    {μ : Fin 4} {x : Fine} (hx : IsInteriorBond S (fineSet S X) μ x) : sp S.L S.k n ^ 3 * ‖liftp X U v A₀ P μ x‖ ≤ 2 * t := by
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have hL0 : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  have htA0 := hv.nonneg
  have ht0 := h.nonneg
  have hs2 : 0 < sp S.L S.k n ^ 2 := pow_pos hsp 2
  have hs3 : 0 < sp S.L S.k n ^ 3 := pow_pos hsp 3
  have hUv : ∀ μ x, U.gauge v μ x ∈ G.carrier := hv.gauge_mem
  -- the divergence
  have b1 : ‖Ds2 (aC S) (U.gauge v) (AdF2 v P.K) μ x - Ds2 (aC S) 1 (AdF2 v P.K) μ x‖ ≤
      4 * (6 * tA * t / sp S.L S.k n ^ 3) := by
    have e : Ds2 (aC S) (U.gauge v) (AdF2 v P.K) μ x - Ds2 (aC S) 1 (AdF2 v P.K) μ x =
        ∑ ν, if ν ≠ μ then (aC S)⁻¹ • (Ad (U.gauge v ν (x - unit _ ν))⁻¹ (AdF2 v P.K ν μ (x - unit _ ν)) -
          AdF2 v P.K ν μ (x - unit _ ν)) else 0 := by
      show (∑ ν, if ν ≠ μ then Dbw (aC S) (U.gauge v) ν (AdF2 v P.K ν μ) x else 0) -
        (∑ ν, if ν ≠ μ then Dbw (aC S) 1 ν (AdF2 v P.K ν μ) x else 0) = _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      split_ifs
      · show (aC S)⁻¹ • (Ad (U.gauge v ν (x - unit _ ν))⁻¹ (AdF2 v P.K ν μ (x - unit _ ν)) - AdF2 v P.K ν μ x) -
          (aC S)⁻¹ • (Ad (1 : GLN)⁻¹ (AdF2 v P.K ν μ (x - unit _ ν)) - AdF2 v P.K ν μ x) = _
        rw [_root_.inv_one, Ad_one, ← smul_sub]; congr 1; abel
      · rw [sub_zero]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ ν : Fin 4, ‖if ν ≠ μ then (aC S)⁻¹ • (Ad (U.gauge v ν (x - unit _ ν))⁻¹ (AdF2 v P.K ν μ (x - unit _ ν)) -
        AdF2 v P.K ν μ (x - unit _ ν)) else 0‖ ≤ 6 * tA * t / sp S.L S.k n ^ 3 := fun ν => by
      split_ifs with hν
      · set y := x - unit _ ν with hy
        have hp := plaqIn_swap (hx.2 ν hν).2
        set W := AdF2 v P.K ν μ y with hW
        have h2 : ‖Ad (U.gauge v ν y)⁻¹ W - W‖ = ‖Ad (U.gauge v ν y) W - W‖ := by
          have e2 : Ad (U.gauge v ν y) (Ad (U.gauge v ν y)⁻¹ W - W) = -(Ad (U.gauge v ν y) W - W) := by
            rw [Ad_sub, ← Ad_mul, mul_inv_cancel, Ad_one]; abel
          rw [← SmallPlaquettes.norm_Ad_unitary G (hUv ν y), e2, norm_neg]
        have h3 := hv.norm_Ad_sub_le (μ := ν) (x := y) ⟨hp.1, hp.2.1⟩ W
        have h4 : ‖W‖ ≤ t / sp S.L S.k n ^ 2 := by
          show ‖Ad (v y) (P.K ν μ y)‖ ≤ _
          rw [SmallPlaquettes.norm_Ad_unitary G (hv.hv _)]
          exact (le_div_iff₀' hs2).2 (h.K_sup ν μ y hν hp)
        rw [norm_aC_inv_smul, h2]
        refine (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) (inv_nonneg.2 ha.le)).trans_eq ?_
        rw [sp_eq]; field_simp
      · rw [norm_zero]; positivity
    refine (Finset.sum_le_sum fun ν _ => h1 ν).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  -- the difference of the function
  have b2 : ‖D0 (aC S) (U.gauge v) (AdF0 v P.ψ) μ x - D0 (aC S) (expMul (aC S) (liftB X v A₀ P.A) 1) (AdF0 v P.ψ) μ x‖ ≤
      6 * t * t / sp S.L S.k n ^ 3 := by
    set W : Mat := Ad (U.gauge v μ x) (AdF0 v P.ψ (x + unit _ μ)) with hW
    have e1 : (P.cfg U).gauge v μ x = expU (Complex.I • (aC S • AdF1 v P.A μ x)) * U.gauge v μ x := by
      rw [show (P.cfg U).gauge v = expMul (aC S) (AdF1 v P.A) (U.gauge v) from (DirectAction.expMul_gauge' (aC S) U P.A v).symm,
        expMul_aC]
    have e2 : D0 (aC S) (U.gauge v) (AdF0 v P.ψ) μ x - D0 (aC S) (expMul (aC S) (liftB X v A₀ P.A) 1) (AdF0 v P.ψ) μ x =
        -((aC S)⁻¹ • (Ad (expU (Complex.I • (aC S • AdF1 v P.A μ x))) W - W)) := by
      show (aC S)⁻¹ • (W - AdF0 v P.ψ x) -
        (aC S)⁻¹ • (Ad (expMul (aC S) (liftB X v A₀ P.A) 1 μ x) (AdF0 v P.ψ (x + unit _ μ)) - AdF0 v P.ψ x) = _
      rw [expMul_liftB h hv ht htA hx.1, e1, Ad_mul, ← smul_sub, ← smul_neg]; congr 1; abel
    have h1 := (h.args hv ht htA hx.1).1
    have h2 : ‖aC S • AdF1 v P.A μ x‖ ≤ t / (S.L : ℝ) ^ n := by
      rw [norm_aC_smul]
      show a0 S * ‖Ad (v x) (P.A μ x)‖ ≤ _
      rw [SmallPlaquettes.norm_Ad_unitary G (hv.hv _), le_div_iff₀ hL0]
      have := h.A_sup μ x hx.1
      rw [sp_eq] at this; linarith only [this]
    have h3 := norm_Ad_exp_sub_le (h1.trans (by norm_num : (1 / 256 : ℝ) ≤ 1 / 32)) W
    have h4 : ‖W‖ ≤ t / sp S.L S.k n ^ 2 := by
      rw [hW, SmallPlaquettes.norm_Ad_unitary G (hUv μ x)]
      show ‖Ad (v _) (P.ψ _)‖ ≤ _
      rw [SmallPlaquettes.norm_Ad_unitary G (hv.hv _)]
      exact (le_div_iff₀' hs2).2 (h.ψ_sup _ hx.1.2)
    rw [e2, norm_neg, norm_aC_inv_smul]
    have h5 : 6 * ‖aC S • AdF1 v P.A μ x‖ * ‖W‖ ≤ 6 * (t / (S.L : ℝ) ^ n) * (t / sp S.L S.k n ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h4 (norm_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_left (h3.trans h5) (inv_nonneg.2 ha.le)).trans_eq ?_
    rw [sp_eq]; field_simp
  have b3 : ‖Ad (v x) (P.p μ x)‖ ≤ t / sp S.L S.k n ^ 3 := by
    rw [SmallPlaquettes.norm_Ad_unitary G (hv.hv _)]; exact (le_div_iff₀' hs3).2 (h.p_sup μ x hx)
  have h1 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b3 b1)) b2)
  have h2 : t / sp S.L S.k n ^ 3 + 4 * (6 * tA * t / sp S.L S.k n ^ 3) + 6 * t * t / sp S.L S.k n ^ 3 =
      (t + 24 * (tA * t) + 6 * (t * t)) / sp S.L S.k n ^ 3 := by ring
  rw [h2] at h1
  have h3 := (le_div_iff₀' hs3).1 h1
  have k1 := mul_le_mul_of_nonneg_right htA ht0
  have k2 := mul_le_mul_of_nonneg_right ht ht0
  refine h3.trans ?_
  linarith only [k1, k2, ht0]

/-- **The numbers of the quintuple** at the scale `n` are at most `T ≥ max{2t_*, 4t + 2t_A}`. -/
theorem BaseNums.num (h : BaseNums G S X n β t U P) (hv : GaugeOn G S X n tA U v A₀) (ht : t ≤ 1 / 256) (htA : tA ≤ 1 / 256)
    (hn : n ≤ S.k) (hβ1 : β ≤ 1) {H : Form1 N (SequenceAverages.N0 S)} {ts T : ℝ} (hH : FieldBounds S X n U β ts H)
    (h1 : 2 * ts ≤ T) (h2 : 4 * t + 2 * tA ≤ T) : (liftQuint X U v A₀ P H).Num X n β T T := by
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have htA0 := hv.nonneg
  have ht0 := h.nonneg
  have k1 := mul_le_mul_of_nonneg_right htA ht0
  have hT : t + 6 * tA * t ≤ T := by linarith only [h2, k1, ht0, htA0]
  have hT1 : t ≤ T := by linarith only [h2, ht0, htA0]
  have hf := (hv.flat1 hn hβ1 hH).mono h1
  have hB : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν,
      liftB X v A₀ P.A ν x = (aC S)⁻¹ • psi (aC S • Ad (v x) (P.A ν x)) (aC S • A₀ ν x) := fun ν x hx => by
    rw [liftB, ite_eq_left hx]
  refine ⟨hf.sup, hf.grad, hf.holder, fun ν x hx => ?_, fun μ ν x hx => ?_, ⟨fun μ ν x hμν hx => ?_, fun μ ν hμν => ?_⟩,
    ⟨fun x hx => ?_, ?_⟩, fun μ x hx => (h.liftp_le hv ht htA hx).trans (by linarith only [h2, ht0, htA0])⟩
  · show _ * ‖liftB X v A₀ P.A ν x‖ ≤ T
    obtain ⟨a1, a2⟩ := h.args hv ht htA hx
    have h32 : (1 / 256 : ℝ) ≤ 1 / 32 := by norm_num
    have b1 := norm_psi_sub_psi_le (X₁ := (0 : Mat)) (Y₁ := 0) (by rw [norm_zero]; norm_num) (by rw [norm_zero]; norm_num) a1 a2
    rw [psi_zero_zero, sub_zero, sub_zero, sub_zero, norm_aC_smul, norm_aC_smul, SmallPlaquettes.norm_Ad_unitary G (hv.hv _)] at b1
    have b2 : ‖liftB X v A₀ P.A ν x‖ ≤ 2 * (‖P.A ν x‖ + ‖A₀ ν x‖) := by
      rw [hB ν x hx, norm_aC_inv_smul, inv_mul_le_iff₀ ha]; exact b1.trans_eq (by ring)
    have b3 := mul_le_mul_of_nonneg_left b2 hsp.le
    have b4 := h.A_sup ν x hx
    have b5 := hv.sup ν x hx
    linarith only [b3, b4, b5, h2, ht0]
  · show _ * ‖dF S (liftB X v A₀ P.A) μ ν x‖ ≤ T
    have x1 : x ∈ bondsOf (fineSet S X) ν := ⟨hx.1, hx.2.2.1⟩
    have x2 : x + unit _ μ ∈ bondsOf (fineSet S X) ν := ⟨hx.2.1, hx.2.2.2⟩
    obtain ⟨a1, a2⟩ := h.args hv ht htA x1
    obtain ⟨a3, a4⟩ := h.args hv ht htA x2
    have b1 := norm_psi_sub_psi_le a1 a2 a3 a4
    have e1 : ∀ B : Form1 N (SequenceAverages.N0 S), ‖B ν (x + unit _ μ) - B ν x‖ = a0 S * ‖dF S B μ ν x‖ := fun B => by
      rw [dF, norm_aC_inv_smul, mul_inv_cancel_left₀ ha.ne']
    have e2 : ‖aC S • Ad (v (x + unit _ μ)) (P.A ν (x + unit _ μ)) - aC S • Ad (v x) (P.A ν x)‖ =
        a0 S * (a0 S * ‖dF S (AdF1 v P.A) μ ν x‖) := by
      rw [← smul_sub, norm_aC_smul]; exact congrArg (a0 S * ·) (e1 (AdF1 v P.A))
    have e3 : ‖aC S • A₀ ν (x + unit _ μ) - aC S • A₀ ν x‖ = a0 S * (a0 S * ‖dF S A₀ μ ν x‖) := by
      rw [← smul_sub, norm_aC_smul, e1]
    rw [e2, e3] at b1
    have b2 : ‖dF S (liftB X v A₀ P.A) μ ν x‖ ≤ 2 * (‖dF S (AdF1 v P.A) μ ν x‖ + ‖dF S A₀ μ ν x‖) := by
      rw [dF, hB ν _ x2, hB ν x x1, ← smul_sub, norm_aC_inv_smul, norm_aC_inv_smul, inv_mul_le_iff₀ ha, inv_mul_le_iff₀ ha]
      exact b1.trans_eq (by ring)
    have b3 := mul_le_mul_of_nonneg_left b2 (sq_nonneg (sp S.L S.k n))
    have b4 := h.dF_le hv hx
    have b5 := hv.grad μ ν x hx
    linarith only [b3, b4, b5, h2, k1, ht0]
  · show _ * ‖Ad (v x) (P.K μ ν x)‖ ≤ T
    rw [SmallPlaquettes.norm_Ad_unitary G (hv.hv _)]; exact (h.K_sup μ ν x hμν hx).trans hT1
  · exact hv.holderF hn hβ1 _ (zero_mem_squareOffsets μ ν) hT
      (fun x x' hb hd => h.K_sup μ ν x' hμν (plaqIn_of_box hn hb hd).2) fun x x' γ => h.K_holder μ ν x x' γ hμν
  · show _ * ‖Ad (v x) (P.ψ x)‖ ≤ T
    rw [SmallPlaquettes.norm_Ad_unitary G (hv.hv _)]; exact (h.ψ_sup x hx).trans hT1
  · refine hv.holderF hn hβ1 _ (by simp [siteOffsets]) hT (fun x x' hb hd => h.ψ_sup x' ?_) h.ψ_holder
    have h3 := (mem_of_box hn siteOffsets_nonempty (o := 0) (by simp [siteOffsets]) hb hd).2
    rwa [cast_zero_offset] at h3

/-! ### The family -/

theorem liftp_mem (hG : G.LieInput) (h : BaseNums G S X n β t U P) (hv : GaugeOn G S X n tA U v A₀) (ht : t ≤ 1 / 256)
    (htA : tA ≤ 1 / 256) (μ : Fin 4) (x : Fine) : liftp X U v A₀ P μ x ∈ G.lieC := by
  have hAd : ∀ (x : Fine) {M : Mat}, M ∈ G.lieC → Ad (v x) M ∈ G.lieC := fun x _ hM =>
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (GaugeGroup.carrier_le_lieCStabilizer (hv.hv x)) hM
  have h1l : ∀ μ x, (1 : Config N (SequenceAverages.N0 S)) μ x ∈ G.complexified := fun _ _ => G.complexified.one_mem
  have hK : ∀ μ ν x, AdF2 v P.K μ ν x ∈ G.lieC := fun μ ν x => hAd x (h.K_mem μ ν x)
  have hψ : ∀ x, AdF0 v P.ψ x ∈ G.lieC := fun x => hAd x (h.ψ_mem x)
  have hsub := @(G.lieCSubmodule hG).sub_mem
  have hU1 : ∀ {u : GLN}, u ∈ G.carrier → ∀ {M : Mat}, M ∈ G.lieC → Ad u M ∈ G.lieC := fun hu _ hM =>
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (GaugeGroup.carrier_le_lieCStabilizer hu) hM
  have hDs : Ds2 (aC S) (U.gauge v) (AdF2 v P.K) μ x ∈ G.lieC := by
    show (∑ ν, if ν ≠ μ then Dbw (aC S) (U.gauge v) ν (AdF2 v P.K ν μ) x else 0) ∈ G.lieC
    refine (G.lieCSubmodule hG).sum_mem fun ν _ => ?_
    split_ifs
    · exact (G.lieCSubmodule hG).smul_mem _ (hsub (hU1 (G.carrier.inv_mem (hv.gauge_mem _ _)) (hK _ _ _)) (hK _ _ _))
    · exact (G.lieCSubmodule hG).zero_mem
  have hD0 : D0 (aC S) (U.gauge v) (AdF0 v P.ψ) μ x ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem _ (hsub (hU1 (hv.gauge_mem _ _) (hψ _)) (hψ _))
  exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (hAd x (h.p_mem μ x)) ((G.lieCSubmodule hG).sub_mem
    hDs (WalkFamilies.Ds2_mem_lieC hG _ h1l hK μ x))) ((G.lieCSubmodule hG).sub_mem
      hD0 (D0_mem_lieC hG _ (expMul_mem _ hG h1l (liftB_mem hG h hv ht htA)) hψ μ x))

lemma matLine_real (hG : G.LieInput) {M : Mat} (hM : M ∈ G.lieC) (r : ℝ) : matLine M (r : ℂ) ∈ G.lie := by
  obtain ⟨p1, p2, -⟩ := GaugeGroup.lieC_parts hG hM
  exact hG.add_mem _ p1 _ (G.smul_mem_lie p2 r)

/-- The forms of the base have values in `𝔤`. -/
structure BaseForms.IsReal (G : GaugeGroup N) (P : BaseForms N S) : Prop where
  A : ∀ μ x, P.A μ x ∈ G.lie
  K : ∀ μ ν x, P.K μ ν x ∈ G.lie
  ψ : ∀ x, P.ψ x ∈ G.lie
  p : ∀ μ x, P.p μ x ∈ G.lie

/-- The pair of real forms over a gauge field is real. -/
theorem BaseForms.IsReal.pair_mem (hG : G.LieInput) (h : P.IsReal G) (hU : ∀ μ x, U μ x ∈ G.carrier) :
    (∀ μ x, P.cfg U μ x ∈ G.carrier) ∧ ∀ μ x, P.second U μ x ∈ G.lie := by
  have hsub : ∀ {Y Z : Mat}, Y ∈ G.lie → Z ∈ G.lie → Y - Z ∈ G.lie := fun hY hZ => by
    rw [sub_eq_add_neg]; exact hG.add_mem _ hY _ (G.neg_mem_lie hZ)
  have hs : ∀ {Y : Mat}, Y ∈ G.lie → (aC S)⁻¹ • Y ∈ G.lie := fun {Y} hY => by
    have ec : (aC S)⁻¹ = (((a0 S)⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv _).symm
    rw [ec]; exact G.smul_mem_lie hY _
  refine ⟨expMul_mem_carrier (a0 S) h.A hU, fun μ x => ?_⟩
  have h1 : Ds2 (aC S) U P.K μ x ∈ G.lie := by
    have h0 : (0 : Mat) ∈ G.lie := by simpa using G.smul_mem_lie (h.ψ x) 0
    have key : ∀ s : Finset (Fin 4), (∑ ν ∈ s, if ν ≠ μ then Dbw (aC S) U ν (P.K ν μ) x else 0) ∈ G.lie := fun s => by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact h0
      | insert ν s hν ih =>
        rw [Finset.sum_insert hν]
        refine hG.add_mem _ ?_ _ ih
        split_ifs
        · exact hs (hsub (G.Ad_mem_lie (G.carrier.inv_mem (hU _ _)) (h.K _ _ _)) (h.K _ _ _))
        · exact h0
    exact key _
  exact hG.add_mem _ (hG.add_mem _ h1 _ (hs (hsub (G.Ad_mem_lie (hU _ _) (h.ψ _)) (h.ψ _)))) _ (h.p μ x)

omit [NeZero N] in
lemma analyticAt_matLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (M : Mat) {z : E → ℂ} {e : E}
    (hz : AnalyticAt ℂ z e) : AnalyticAt ℂ (fun e => matLine M (z e)) e :=
  analyticAt_const.add (hz.smul analyticAt_const)

/-! ### Families of forms which join a base to real forms -/

/-- The neighbourhood `{|Re z| < ε, |Im z| < 1 + ε}` of the segment from `-i` to `i`. -/
def segNhd (ε : ℝ) : Set ℂ := {z | |z.re| < ε ∧ |z.im| < 1 + ε}

lemma isOpen_segNhd (ε : ℝ) : IsOpen (segNhd ε) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter (isOpen_lt Complex.continuous_im.abs continuous_const)

lemma I_mem_segNhd {ε : ℝ} (hε : 0 < ε) : Complex.I ∈ segNhd ε := by
  refine ⟨?_, ?_⟩
  · rw [Complex.I_re, abs_zero]; exact hε
  · rw [Complex.I_im, abs_one]; linarith only [hε]

lemma star_mem_segNhd {ε : ℝ} {z : ℂ} (hz : z ∈ segNhd ε) : star z ∈ segNhd ε := by
  refine ⟨?_, ?_⟩
  · show |(star z).re| < ε
    rw [Complex.star_def, Complex.conj_re]; exact hz.1
  · show |(star z).im| < 1 + ε
    rw [Complex.star_def, Complex.conj_im, abs_neg]; exact hz.2

lemma convex_segNhd (ε : ℝ) : Convex ℝ (segNhd ε) := by
  have h1 : Convex ℝ {z : ℂ | |z.re| < ε} := by
    have e : {z : ℂ | |z.re| < ε} = Complex.reLm ⁻¹' Metric.ball (0 : ℝ) ε := by
      ext z; rw [Set.mem_preimage, mem_ball_zero_iff, Real.norm_eq_abs]; rfl
    rw [e]; exact (convex_ball _ _).linear_preimage _
  have h2 : Convex ℝ {z : ℂ | |z.im| < 1 + ε} := by
    have e : {z : ℂ | |z.im| < 1 + ε} = Complex.imLm ⁻¹' Metric.ball (0 : ℝ) (1 + ε) := by
      ext z; rw [Set.mem_preimage, mem_ball_zero_iff, Real.norm_eq_abs]; rfl
    rw [e]; exact (convex_ball _ _).linear_preimage _
  exact h1.inter h2

/-- **A family of forms through `P`** (Core, `def:other-terms`, "Continuation along a formation"): the forms are holomorphic functions of a number `z`
near the segment from `-i` to `i`, they have values in `𝔤` at the real numbers, they are the forms `P` at `z = i`, and their numbers are at most `t`. -/
structure BaseFam (G : GaugeGroup N) (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (n : ℕ) (β t : ℝ) (U : Config N (SequenceAverages.N0 S))
    (P : BaseForms N S) (ε : ℝ) (Pf : ℂ → BaseForms N S) : Prop where
  pos : 0 < ε
  anA : ∀ z ∈ segNhd ε, ∀ μ x, AnalyticAt ℂ (fun z => (Pf z).A μ x) z
  anK : ∀ z ∈ segNhd ε, ∀ μ ν x, AnalyticAt ℂ (fun z => (Pf z).K μ ν x) z
  anψ : ∀ z ∈ segNhd ε, ∀ x, AnalyticAt ℂ (fun z => (Pf z).ψ x) z
  anp : ∀ z ∈ segNhd ε, ∀ μ x, AnalyticAt ℂ (fun z => (Pf z).p μ x) z
  at_I : Pf Complex.I = P
  real : ∀ r : ℝ, (r : ℂ) ∈ segNhd ε → (Pf r).IsReal G
  nums : ∀ z ∈ segNhd ε, BaseNums G S X n β t U (Pf z)

/-- **A function of the pairs which is holomorphic along a family of moved pairs** through the pair of the forms `P` over `U`: the pairs of a family of
forms through `P` with the numbers `t₁`, moved by the fields with values in `𝔤^c` whose numbers at the scale `n` are less than `t_*`; the real ones among
these pairs, and all those over `P`, lie in the set `𝔇`, and at the latter the function is bounded by `ϱ`. -/
structure PairFam (hG : G.LieInput) (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (n : ℕ) (β : ℝ)
    (U : Config N (SequenceAverages.N0 S)) (P : BaseForms N S) (t₁ ts : ℝ)
    (𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ) (ϱ : ℝ) : Prop where
  fam : ∃ (ε : ℝ) (Pf : ℂ → BaseForms N S), BaseFam G S X n β t₁ U P ε Pf ∧
    (∀ A : Form1 N (SequenceAverages.N0 S), (∀ ν x, A ν x ∈ G.lieC) → ∀ h < ts, FieldBounds S X n U β h A → ∀ z ∈ segNhd ε,
      AnalyticAt ℂ (fun e : Form1 N (SequenceAverages.N0 S) × ℂ => f (pairMove hG ((Pf e.2).cfg U, (Pf e.2).second U) (projF hG S e.1))) (A, z)) ∧
    ∀ A : Form1 N (SequenceAverages.N0 S), (∀ ν x, A ν x ∈ G.lie) → ∀ h < ts, FieldBounds S X n U β h A → ∀ r : ℝ, (r : ℂ) ∈ segNhd ε →
      pairMove hG ((Pf r).cfg U, (Pf r).second U) A ∈ 𝔇
  mem : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ ν x, A ν x ∈ G.lieC) → ∀ h < ts, FieldBounds S X n U β h A →
    pairMove hG (P.cfg U, P.second U) A ∈ 𝔇
  bound : ∀ A : Form1 N (SequenceAverages.N0 S), (∀ ν x, A ν x ∈ G.lieC) → ∀ h < ts, FieldBounds S X n U β h A →
    ‖f (pairMove hG (P.cfg U, P.second U) A)‖ ≤ ϱ

/-- **`prop:finer-explicit`**, the first bound of `eq:finer-derivative` at the moved pairs over a general pair, with the number
`T ≥ max{2t_*, 4t₁ + 2t_A}`, `t₁` being the number of the family through the forms of the pair. -/
theorem PairFam.norm_sub_le {ts ϱ ϱ' : ℝ} {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {x₀ : Site (SequenceAverages.N0 S)}
    {crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ} {δ : ℝ} (hF : PairFam hG S X n β U P t ts 𝔇 f ϱ) (hsimple : G.IsSimple)
    (hjn : j ≤ n) (hn : n ≤ S.k) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {w₀ : QWeights} {Λ : ℝ} (hw₀ : w₀.Le N Λ)
    (hf : TrivTerm hG X j β w₀ 𝔇 f ϱ') (hg : BoxGeom S X j δ x₀ crd)
    (hv : GaugeOn G S X n tA U v A₀) (ht : t ≤ 1 / 256) (htA : tA ≤ 1 / 256) {T : ℝ} (h1 : 2 * ts ≤ T)
    (h2 : 4 * t + 2 * tA ≤ T) (hT : FinerCond S j n δ Λ T) {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ ν x, A ν x ∈ G.lieC)
    {h : ℝ} (hh : h < ts) (hAb : FieldBounds S X n U β h A) :
    ‖f (pairMove hG (P.cfg U, P.second U) A) - f (1, 0)‖ ≤
      32 * ϱ' * (Λ * δ * T) ^ 2 / ((S.L : ℝ) ^ (n - j)) ^ 4 := by
  obtain ⟨ε, Pf, hB, hFa, hFm⟩ := hF.fam
  obtain ⟨C, hC0, hC⟩ := exists_fieldBounds_fieldOf hG X n U β
  obtain ⟨fl, hfl⟩ : ∃ fl : (FIdx hG S ⊕ Unit → ℂ) → Form1 N (SequenceAverages.N0 S),
      ∀ w, fl w = fieldOf hG S fun i => w (.inl i) := ⟨_, fun _ => rfl⟩
  have fl_add : ∀ w w', fl (w + w') = fl w + fl w' := fun w w' => by rw [hfl, hfl, hfl]; exact fieldOf_add _ _
  have fl_smul : ∀ (c : ℂ) w, fl (c • w) = c • fl w := fun c w => by rw [hfl, hfl]; exact fieldOf_smul c _
  have fl_mem : ∀ w ν x, fl w ν x ∈ G.lieC := fun w => by rw [hfl]; exact fieldOf_mem _
  have fl_an : ∀ w ν x, AnalyticAt ℂ (fun w => fl w ν x) w := fun w ν x => by
    have e : AnalyticAt ℂ (fun w : FIdx hG S ⊕ Unit → ℂ => fun i => w (.inl i)) w := analyticAt_pi_iff.2 fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : FIdx hG S ⊕ Unit => ℂ) (.inl i)).analyticAt w
    simp only [hfl]
    exact AnalyticAt.comp (x := w) (f := fun w : FIdx hG S ⊕ Unit → ℂ => fun i => w (.inl i)) (analyticAt_fieldOf _ ν x) e
  have z_an : ∀ w, AnalyticAt ℂ (fun w : FIdx hG S ⊕ Unit → ℂ => w (.inr ())) w := fun w =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : FIdx hG S ⊕ Unit => ℂ) (.inr ())).analyticAt w
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Set (FIdx hG S ⊕ Unit → ℂ), Ω = {w | (∃ h < ts, FieldBounds S X n U β h (fl w)) ∧ w (.inr ()) ∈ segNhd ε} :=
    ⟨_, rfl⟩
  have hΩ' : ∀ w, w ∈ Ω ↔ (∃ h < ts, FieldBounds S X n U β h (fl w)) ∧ w (.inr ()) ∈ segNhd ε := fun w => by rw [hΩ]; rfl
  have ho : IsOpen Ω := by
    refine Metric.isOpen_iff.2 fun w hw => ?_
    obtain ⟨⟨h₁, a1, a2⟩, a3⟩ := (hΩ' w).1 hw
    have hC1 : 0 < C + 1 := by linarith only [hC0]
    obtain ⟨d, hd, hdb⟩ := Metric.isOpen_iff.1 (isOpen_segNhd ε) _ a3
    refine ⟨min ((ts - h₁) / (C + 1)) d, lt_min (div_pos (sub_pos.2 a1) hC1) hd, fun w' hw' => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, lt_min_iff, lt_div_iff₀ hC1] at hw'
    have b0 : ‖fun i : FIdx hG S => (w' - w) (.inl i)‖ ≤ ‖w' - w‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (w' - w) (.inl i)
    refine (hΩ' w').2 ⟨⟨h₁ + C * ‖w' - w‖, ?_, ?_⟩, ?_⟩
    · have := norm_nonneg (w' - w)
      linarith only [hw'.1, this]
    · have h3 := a2.add ((hC fun i => (w' - w) (.inl i)).mono_h (mul_le_mul_of_nonneg_left b0 hC0))
      have e : fl w + fieldOf hG S (fun i => (w' - w) (.inl i)) = fl w' := by
        rw [← hfl (w' - w), ← fl_add, add_sub_cancel]
      rwa [e] at h3
    · refine hdb ?_
      rw [Metric.mem_ball, dist_eq_norm]
      exact (norm_le_pi_norm (w' - w) (.inr ())).trans_lt hw'.2
  have hc : Convex ℝ Ω := by
    intro w hw w' hw' a b ha hb hab
    obtain ⟨⟨h₁, a1, a2⟩, a3⟩ := (hΩ' w).1 hw
    obtain ⟨⟨h₂, a1', a2'⟩, a3'⟩ := (hΩ' w').1 hw'
    have key : ∀ {p q r : ℝ}, p < r → q < r → a * p + b * q < r := fun {p q r} hp hq => by
      have e2 : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
      rw [e2]
      rcases ha.eq_or_lt with h0 | h0
      · have hb1 : b = 1 := by linarith only [hab, h0]
        rw [← h0, hb1, zero_mul, zero_mul, zero_add, zero_add, one_mul, one_mul]; exact hq
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp h0) (mul_le_mul_of_nonneg_left hq.le hb)
    have na : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha]
    have nb : ‖(b : ℂ)‖ = b := by rw [Complex.norm_real, Real.norm_of_nonneg hb]
    refine (hΩ' _).2 ⟨⟨a * h₁ + b * h₂, key a1 a1', ?_⟩, ?_⟩
    · have e : a • w + b • w' = (a : ℂ) • w + (b : ℂ) • w' := rfl
      rw [e, fl_add, fl_smul, fl_smul]
      exact (a2.smul na.le).add (a2'.smul nb.le)
    · exact convex_segNhd ε a3 a3' ha hb hab
  have hst : ∀ w ∈ Ω, star w ∈ Ω := fun w hw => by
    obtain ⟨⟨h₁, a1, a2⟩, a3⟩ := (hΩ' w).1 hw
    refine (hΩ' _).2 ⟨⟨h₁, a1, ?_⟩, ?_⟩
    · have e : fl (star w) = fun ν x => (fl w ν x)ᴴ := by rw [hfl, hfl]; exact fieldOf_star _
      rw [e]; exact a2.conjTranspose hv.hU
    · exact star_mem_segNhd a3
  -- the family of the quintuples
  have hN : ∀ w ∈ Ω, BaseNums G S X n β t U (Pf (w (.inr ()))) := fun w hw => hB.nums _ ((hΩ' w).1 hw).2
  have hzr : ∀ w : FIdx hG S ⊕ Unit → ℂ, star w = w → ∃ r : ℝ, w (.inr ()) = r := fun w hw => by
    have h3 : star (w (.inr ())) = w (.inr ()) := congrFun hw (.inr ())
    exact ⟨_, (Complex.conj_eq_iff_re.1 h3).symm⟩
  have hfr : ∀ w : FIdx hG S ⊕ Unit → ℂ, star w = w → ∀ ν x, fl w ν x ∈ G.lie := fun w hw => by
    rw [hfl]; exact fieldOf_lie (funext fun i => congrFun hw (.inl i))
  have hAd : ∀ (x : Fine) {M : Mat}, M ∈ G.lieC → Ad (v x) M ∈ G.lieC := fun x _ hM =>
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (GaugeGroup.carrier_le_lieCStabilizer (hv.hv x)) hM
  have hBan : ∀ w ∈ Ω, ∀ ν x, AnalyticAt ℂ (fun w => liftB X v A₀ (Pf (w (.inr ()))).A ν x) w := fun w hw ν x => by
    unfold liftB
    by_cases hx : x ∈ bondsOf (fineSet S X) ν
    · simp only [hx, ↓reduceIte]
      obtain ⟨b1, b2⟩ := (hN w hw).args hv ht htA hx
      refine (analyticAt_psi_comp ?_ analyticAt_const (by linarith only [b1, b2])).fun_const_smul
      exact (SFBounds.Ad_analyticAt analyticAt_const (AnalyticAt.comp (x := w) (f := fun w : FIdx hG S ⊕ Unit → ℂ => w (.inr ())) (hB.anA _ ((hΩ' w).1 hw).2 ν x) (z_an w))).fun_const_smul
    · simp only [hx, ↓reduceIte]; exact analyticAt_const
  have hKan : ∀ w ∈ Ω, ∀ μ ν x, AnalyticAt ℂ (fun w : FIdx hG S ⊕ Unit → ℂ => AdF2 v (Pf (w (.inr ()))).K μ ν x) w := fun w hw μ ν x =>
    SFBounds.Ad_analyticAt analyticAt_const (AnalyticAt.comp (x := w) (f := fun w : FIdx hG S ⊕ Unit → ℂ => w (.inr ())) (hB.anK _ ((hΩ' w).1 hw).2 μ ν x) (z_an w))
  have hψan : ∀ w ∈ Ω, ∀ x, AnalyticAt ℂ (fun w : FIdx hG S ⊕ Unit → ℂ => AdF0 v (Pf (w (.inr ()))).ψ x) w := fun w hw x =>
    SFBounds.Ad_analyticAt analyticAt_const (AnalyticAt.comp (x := w) (f := fun w : FIdx hG S ⊕ Unit → ℂ => w (.inr ())) (hB.anψ _ ((hΩ' w).1 hw).2 x) (z_an w))
  have hpan : ∀ w ∈ Ω, ∀ μ x, AnalyticAt ℂ (fun w => liftp X U v A₀ (Pf (w (.inr ()))) μ x) w := fun w hw μ x => by
    have c1 : AnalyticAt ℂ (fun w : FIdx hG S ⊕ Unit → ℂ => Ad (v x) ((Pf (w (.inr ()))).p μ x)) w :=
      SFBounds.Ad_analyticAt analyticAt_const (AnalyticAt.comp (x := w) (f := fun w : FIdx hG S ⊕ Unit → ℂ => w (.inr ())) (hB.anp _ ((hΩ' w).1 hw).2 μ x) (z_an w))
    have c2 : ∀ V : Config N (SequenceAverages.N0 S),
        AnalyticAt ℂ (fun w : FIdx hG S ⊕ Unit → ℂ => Ds2 (aC S) V (AdF2 v (Pf (w (.inr ()))).K) μ x) w := fun V =>
      analyticAt_Ds2 (U := fun _ => V) (K := fun w : FIdx hG S ⊕ Unit → ℂ => AdF2 v (Pf (w (.inr ()))).K)
        (fun _ _ => analyticAt_const) (hKan w hw) μ x
    have c3 : AnalyticAt ℂ (fun w : FIdx hG S ⊕ Unit → ℂ => D0 (aC S) (U.gauge v) (AdF0 v (Pf (w (.inr ()))).ψ) μ x) w :=
      analyticAt_D0 (U := fun _ => U.gauge v) (ψ := fun w : FIdx hG S ⊕ Unit → ℂ => AdF0 v (Pf (w (.inr ()))).ψ)
        analyticAt_const (hψan w hw)
    have c4 : AnalyticAt ℂ (fun w : FIdx hG S ⊕ Unit → ℂ =>
        D0 (aC S) (expMul (aC S) (liftB X v A₀ (Pf (w (.inr ()))).A) 1) (AdF0 v (Pf (w (.inr ()))).ψ) μ x) w :=
      analyticAt_D0 (U := fun w : FIdx hG S ⊕ Unit → ℂ => expMul (aC S) (liftB X v A₀ (Pf (w (.inr ()))).A) 1)
        (ψ := fun w : FIdx hG S ⊕ Unit → ℂ => AdF0 v (Pf (w (.inr ()))).ψ)
        (analyticAt_expMul (U := fun _ => 1) (hBan w hw μ x) analyticAt_const) (hψan w hw)
    exact (c1.add ((c2 (U.gauge v)).sub (c2 1))).add (c3.sub c4)
  have hAan : ∀ w ν x, AnalyticAt ℂ (fun w => AdF1 v (fl w) ν x) w := fun w ν x =>
    SFBounds.Ad_analyticAt analyticAt_const (fl_an w ν x)
  have hQa : ∀ w ∈ Ω, AnQuint (fun w => liftQuint X U v A₀ (Pf (w (.inr ()))) (fl w)) w := fun w hw =>
    { A := hAan w, B := hBan w hw, K := hKan w hw, ψ := hψan w hw, p := hpan w hw }
  have hQl : ∀ w ∈ Ω, (liftQuint X U v A₀ (Pf (w (.inr ()))) (fl w)).InLie G := fun w hw => by
    have h3 := hN w hw
    refine ⟨fun ν x => hAd x (fl_mem w ν x), liftB_mem hG h3 hv ht htA, fun μ ν x => hAd x (h3.K_mem μ ν x),
      fun x => hAd x (h3.ψ_mem x), liftp_mem hG h3 hv ht htA, fun μ ν x => ?_⟩
    show Ad (v x) ((Pf (w (.inr ()))).K ν μ x) = -Ad (v x) ((Pf (w (.inr ()))).K μ ν x)
    rw [h3.skew μ ν x, Ad_neg]
  have hQn : ∀ w ∈ Ω, (liftQuint X U v A₀ (Pf (w (.inr ()))) (fl w)).Num X n β T T := fun w hw => by
    obtain ⟨⟨h₁, a1, a2⟩, -⟩ := (hΩ' w).1 hw
    exact (hN w hw).num hv ht htA hn hβ1 (a2.mono_h a1.le) h1 (by linarith only [h2])
  have hQr : ∀ w ∈ Ω, star w = w → ∀ ν, (liftQuint X U v A₀ (Pf (w (.inr ()))) (fl w)).A ν x₀ ∈ G.lie ∧
      (liftQuint X U v A₀ (Pf (w (.inr ()))) (fl w)).B ν x₀ ∈ G.lie := fun w hw hwr ν => by
    obtain ⟨r, hr⟩ := hzr w hwr
    refine ⟨G.Ad_mem_lie (hv.hv x₀) (hfr w hwr ν x₀), ?_⟩
    have hx := hg.base ν
    obtain ⟨b1, b2⟩ := (hN w hw).args hv ht htA hx
    show liftB X v A₀ (Pf (w (.inr ()))).A ν x₀ ∈ G.lie
    rw [liftB, ite_eq_left hx]
    have ec : (aC S)⁻¹ = (((a0 S)⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv _).symm
    rw [ec]
    refine G.smul_mem_lie (GaugeGroup.psi_mem_lie hG (G.smul_mem_lie (G.Ad_mem_lie (hv.hv x₀) ?_) _) (G.smul_mem_lie (hv.hA ν x₀) _)
      (by linarith only [b1, b2])) _
    show (Pf (w (.inr ()))).A ν x₀ ∈ G.lie
    rw [hr]; exact (hB.real r (hr ▸ ((hΩ' w).1 hw).2)).A ν x₀
  -- the family of the pairs
  obtain ⟨q, hq⟩ : ∃ q : (FIdx hG S ⊕ Unit → ℂ) → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S),
      ∀ w, q w = pairMove hG ((Pf (w (.inr ()))).cfg U, (Pf (w (.inr ()))).second U) (fl w) := ⟨_, fun _ => rfl⟩
  have hqa : AnalyticOnNhd ℂ (fun w => f (q w)) Ω := fun w hw => by
    obtain ⟨⟨h₁, a1, a2⟩, a3⟩ := (hΩ' w).1 hw
    have h3 := hFa (fl w) (fl_mem _) h₁ a1 a2 (w (.inr ())) a3
    have h4 : AnalyticAt ℂ (fun w => (fl w, w (.inr ()))) w :=
      (analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun x => fl_an w ν x).prod (z_an w)
    have h5 : (fun w => f (q w)) = (fun e : Form1 N (SequenceAverages.N0 S) × ℂ =>
        f (pairMove hG ((Pf e.2).cfg U, (Pf e.2).second U) (projF hG S e.1))) ∘ fun w => (fl w, w (.inr ())) := by
      funext w
      show _ = f (pairMove hG _ (projF hG S (fl w)))
      rw [projF_of_mem (fl_mem _), hq]
    rw [h5]; exact AnalyticAt.comp h3 h4
  have hqr : ∀ w ∈ Ω, star w = w → q w ∈ 𝔇 ∧ IsRealPair G (q w) := fun w hw hwr => by
    obtain ⟨⟨h₁, a1, a2⟩, a3⟩ := (hΩ' w).1 hw
    obtain ⟨r, hr⟩ := hzr w hwr
    have a4 := hfr w hwr
    rw [hr] at a3
    obtain ⟨c1, c2⟩ := (hB.real r a3).pair_mem hG hv.hU
    have c3 := expMul_mem_carrier (a0 S) a4 c1
    have hsub : ∀ {Y Z : Mat}, Y ∈ G.lie → Z ∈ G.lie → Y - Z ∈ G.lie := fun hY hZ => by
      rw [sub_eq_add_neg]; exact hG.add_mem _ hY _ (G.neg_mem_lie hZ)
    have e : q w = pairMove hG ((Pf r).cfg U, (Pf r).second U) (fl w) := by rw [hq, hr]
    rw [e]
    refine ⟨hFm _ a4 h₁ a1 a2 r a3, c3, fun μ x => ?_⟩
    have e2 : movedSecond S hG ((Pf r).cfg U) ((Pf r).second U) (fl w) 0 μ x = (Pf r).second U μ x +
        (current (aC S) hG (expMul (aC S) (fl w) ((Pf r).cfg U)) μ x - current (aC S) hG ((Pf r).cfg U) μ x) := by
      have e5 : D0 (aC S) ((Pf r).cfg U) (0 : Form0 N (SequenceAverages.N0 S)) μ x = 0 := by simp [D0, Dfw, Ad]
      rw [movedSecond, e5, Fcur]; abel
    show movedSecond S hG ((Pf r).cfg U) ((Pf r).second U) (fl w) 0 μ x ∈ G.lie
    rw [e2]
    exact hG.add_mem _ (c2 μ x) _ (hsub (current_mem_lie hG (a0 S) c3 μ x) (current_mem_lie hG (a0 S) c1 μ x))
  obtain ⟨w', hw'⟩ := exists_fieldOf (hG := hG) hA
  have hflw : fl (Sum.elim w' fun _ => Complex.I) = A := by rw [hfl]; exact hw'
  have hmem : (Sum.elim w' fun _ => Complex.I) ∈ Ω := (hΩ' _).2 ⟨⟨h, hh, by rw [hflw]; exact hAb⟩, I_mem_segNhd hB.pos⟩
  have h3 := hf.family_scale_le hsimple hjn hn hβ0 hβ1 hw₀ hg hT ho hc hst hQa hQl hQn hQr hqa hqr hv.hv
    (fun w hw _ μ x hx => by rw [hq]; exact liftQuint_cfg (hG := hG) (hN w hw) hv ht htA (fl w) hx)
    (fun w hw _ μ x hx => by rw [hq]; exact liftQuint_second (hG := hG) (hN w hw) hv ht htA (fl w) hx) hmem
  rw [hq, hflw] at h3
  have e : Pf ((Sum.elim w' fun _ => Complex.I) (.inr ())) = P := hB.at_I
  rw [e] at h3
  exact h3

end CoreLean.WilsonLoop

end
