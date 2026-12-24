module

public import CoreLean.LAVIc
public import CoreLean.CubeBall
public import CoreLean.GridDG29
public import CoreLean.LAA2FieldReal
public import CoreLean.LAIII16

@[expose] public section

/-! # `prop:localised-action`(vi), the action terms

BALABAN_CORE.tex, proof of `prop:localised-action`(vi), "the constituents of the first two kinds", the action terms:
"For an action term `τ = (j, z)` with `X̂' ⊂ Y` the cube `X'` lies in `Ω_{j−1}`, where the units are at least `a_j/L`.
The maps `Ad^{±1}_{𝐔(b)}` change the operator norm by a factor of at most `e^{2a₀‖A'(b)‖} ⩽ 2`, and by (a), (b), and
Corollary `cor:moved-plaquette` with the unit `a_j/L` and `ρ ≔ n'`, the plaquettes of `𝐔` on `X'` are at most
`(t + 10√N n')(La₀/a_j)²`; so the hypotheses of Lemma `lem:direct-action` hold with `α ≔ L²(t + 10√N n')`."

In Lean the plaquettes are bounded in the trace norm `|·|`, and `cor:moved-plaquette` bounds the operator norm of the
difference of the moved and the unmoved plaquette; the operator norm of `U(∂p) − id` is at most `√N|U(∂p) − id|`, so the
bound reads `(√N t + 10n')(a₀/a_{j−1})²` and `α = L²(√N t + 10n')`; the condition `√Nα ⩽ 1/512` is a condition of the
same kind on `c''_loc`.
* `b_components`: the two terms of the bound (b) at a site, componentwise;
* `action_cube_bounds`: on a set `C` of sites of `Y^♯ ∩ Y^∼ ∩ Z` in `Ω_i`, the transports of the pair change the
  operator norm by a factor of at most `2`, and its plaquettes are at most `(√N t + 10n')(a₀/a_i)²`;
* `layer_action_bounds`: the hypothesis on the action terms of `VconsQ_layer`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

omit [NeZero N] in
/-- **The bound (b) of (vi) componentwise.** -/
theorem b_components (S : SeqDom) {Ysh : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    {A' : Form1 N (SequenceAverages.N0 S)} {n' : ℝ}
    (hb : ∀ x ∈ fineSet S Ysh, vectorBlockSpacing S x * ‖fun μ => A' μ x‖ +
      vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (aC S) U A' q x‖ ≤ n')
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ fineSet S Ysh) :
    (∀ μ, vectorBlockSpacing S x * ‖A' μ x‖ ≤ n') ∧
      ∀ μ ν, vectorBlockSpacing S x ^ 2 * ‖Transports.gradU (aC S) U A' (μ, ν) x‖ ≤ n' := by
  have h := hb x hx
  have hv := vectorBlockSpacing_pos S x
  have h1 : 0 ≤ vectorBlockSpacing S x * ‖fun μ => A' μ x‖ := by positivity
  have h2 : 0 ≤ vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (aC S) U A' q x‖ := by
    positivity
  refine ⟨fun μ => ?_, fun μ ν => ?_⟩
  · have h3 : vectorBlockSpacing S x * ‖A' μ x‖ ≤ vectorBlockSpacing S x * ‖fun μ => A' μ x‖ :=
      mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ => A' μ x) μ) hv.le
    linarith only [h, h2, h3]
  · have h3 : vectorBlockSpacing S x ^ 2 * ‖Transports.gradU (aC S) U A' (μ, ν) x‖ ≤
        vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (aC S) U A' q x‖ :=
      mul_le_mul_of_nonneg_left
        (norm_le_pi_norm (fun q : Fin 4 × Fin 4 => Transports.gradU (aC S) U A' q x) (μ, ν)) (by positivity)
    linarith only [h, h1, h3]

/-- **The transports and the plaquettes of the pair on a set of sites in `Ω_i`** (see the module documentation). -/
theorem action_cube_bounds {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {Ysh Yt Zq : Set (Tor (ellT S.L S.mT))}
    (U : Config N (SequenceAverages.N0 S)) (hUG : ∀ μ x, U μ x ∈ G.carrier) (A' : Form1 N (SequenceAverages.N0 S))
    {t n' : ℝ} (ht : 0 ≤ t) (hn' : 0 ≤ n') (hn88 : n' ≤ 1 / 88) (hsN : Real.sqrt N * t ≤ 1 / 512)
    (hn5 : n' ≤ 1 / 512) (hB : RetainedBaseFieldBounds (S := S) hG (fineSet S Yt) U t)
    (hb : ∀ x ∈ fineSet S Ysh, vectorBlockSpacing S x * ‖fun μ => A' μ x‖ +
      vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (aC S) U A' q x‖ ≤ n')
    (q : PairOn (N := N) S Zq) (Ux : SupportedConfig S (fineSet S Zq) N) (Ax : XBonds S Zq → Mat)
    (hUx : ∀ b, Ux b = U b.val.1 b.val.2) (hAx : ∀ b, Ax b = A' b.val.1 b.val.2)
    (hrep : ∀ b, q.1 b = expU ((Complex.I * aC S) • Ax b) * Ux b)
    {i : ℕ} (hik : i ≤ S.k) {C : Set (Site (SequenceAverages.N0 S))} (hCY : C ⊆ fineSet S Ysh)
    (hCt : C ⊆ fineSet S Yt) (hCZ : C ⊆ fineSet S Zq) (hCi : ∀ y ∈ C, S.ef y ∈ S.Ω i) :
    (∀ μ y, y ∈ C → y + unit _ μ ∈ C → ∀ Z : Mat, ‖Ad (pairConfig S q μ y) Z‖ ≤ 2 * ‖Z‖) ∧
    ∀ μ ν y, μ ≠ ν → PlaqIn C μ ν y →
      hs (((plaq (pairConfig S q) μ ν y : GLN) : Mat) - 1) ≤
        (Real.sqrt N * t + 10 * n') * (a0 S / sp S.L S.k i) ^ 2 := by
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have ha0 := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos i
  -- the configuration of the pair on the bonds of `Zq` is `e^{ia₀A'}U`
  have hcfg : ∀ μ y, y ∈ fineSet S Zq → y + unit _ μ ∈ fineSet S Zq →
      pairConfig S q μ y = MovedPlaquette.move U A' (a0 S) μ y := fun μ y h0 h1 => by
    have hbd : (μ, y) ∈ supportBondSet S (fineSet S Zq) := ⟨h0, h1⟩
    show supportedConfigValue S (fineSet S Zq) q.1 μ y = _
    rw [configValue_on S q.1 hbd, hrep, hAx, hUx]
    show expU ((Complex.I * aC S) • A' μ y) * U μ y =
      expU (Complex.I • (((a0 S : ℝ) : ℂ) • A' μ y)) * U μ y
    rw [mul_smul]
  refine ⟨fun μ y hy hy' Z => ?_, fun μ ν y hμν hP => ?_⟩
  · -- `‖Ad_{𝐔(b)}Z‖ ⩽ e^{2a₀‖A'(b)‖}‖Z‖ ⩽ 2‖Z‖`
    have hU : U.IsGaugeField := fun μ x => G.unitary _ (hUG μ x)
    have hA1 : ∀ κ w, w ∈ fineSet S Ysh → w + unit _ κ ∈ fineSet S Ysh → sp S.L S.k 0 * ‖A' κ w‖ ≤ n' :=
      fun κ w hw _ => by
        have h0 : sp S.L S.k 0 ≤ vectorBlockSpacing S w := by
          rw [WalkFamilies.sp_eq_a0 0, pow_zero, one_mul]; exact CoreLean.RetainedGauge.a0_le_correctionSpacing S w
        exact (mul_le_mul_of_nonneg_right h0 (norm_nonneg _)).trans ((b_components S hb hw).1 κ)
    have h2 := moved_hol_le_two (S := S) (X := Ysh) (i := 0) hU hn' hn88 hA1 [⟨y, μ, true⟩]
      (fun b hb' => by
        rw [List.mem_singleton] at hb'
        subst hb'
        exact ⟨hCY hy, by simpa [Bond.plus] using hCY hy'⟩)
      (by simp) Z
    rw [hol_singleton] at h2
    have e : MovedPlaquette.move U A' (a0 S) μ y = AverageHolo.moveC U (((a0 S : ℝ) : ℂ) • A') μ y := by
      simp only [MovedPlaquette.move, AverageHolo.moveC, Pi.smul_apply]
    rw [hcfg μ y (hCZ hy) (hCZ hy'), e]
    exact h2
  · -- `cor:moved-plaquette` with the unit `a_i` and `ρ = n'`
    have hνμ : y + unit _ ν + unit _ μ ∈ C := by rw [add_right_comm]; exact hP.2.2.2
    have hpl : plaq (pairConfig S q) μ ν y = plaq (MovedPlaquette.move U A' (a0 S)) μ ν y :=
      SmallPlaquettes.plaq_congr _ _ μ ν y (hcfg μ y (hCZ hP.1) (hCZ hP.2.1))
        (hcfg ν _ (hCZ hP.2.1) (hCZ hP.2.2.2)) (hcfg μ _ (hCZ hP.2.2.1) (hCZ hνμ))
        (hcfg ν y (hCZ hP.1) (hCZ hP.2.2.1))
    have hPt : PlaqIn (fineSet S Yt ∩ S.toDomSeq.Ω i) μ ν y :=
      ⟨⟨hCt hP.1, hCi _ hP.1⟩, ⟨hCt hP.2.1, hCi _ hP.2.1⟩, ⟨hCt hP.2.2.1, hCi _ hP.2.2.1⟩,
        ⟨hCt hP.2.2.2, hCi _ hP.2.2.2⟩⟩
    have hPU := (hB i hik).1 μ ν y hPt
    have hsa : ∀ w ∈ C, sp S.L S.k i ≤ vectorBlockSpacing S w := fun w hw =>
      WalkFamilies.sp_le_vectorBlockSpacing S (hCi w hw)
    have hA : ∀ κ w, w ∈ C → sp S.L S.k i * ‖A' κ w‖ ≤ n' := fun κ w hw =>
      (mul_le_mul_of_nonneg_right (hsa w hw) (norm_nonneg _)).trans ((b_components S hb (hCY hw)).1 κ)
    have hD : ∀ κ ρ, sp S.L S.k i ^ 2 * ‖MovedPlaquette.Dcov U A' (a0 S) κ ρ y‖ ≤ n' := fun κ ρ =>
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsp.le (hsa y hP.1) 2) (norm_nonneg _)).trans
        ((b_components S hb (hCY hP.1)).2 κ ρ)
    have hle : a0 S ≤ sp S.L S.k i := by
      rw [WalkFamilies.sp_eq_a0 i]
      exact le_mul_of_one_le_left ha0.le (one_le_pow₀ (by exact_mod_cast S.Lpos))
    obtain ⟨-, hmv⟩ := MovedPlaquette.moved_plaquette G hN1 U hUG A' μ ν y ha0 hle ht hn' hPU (hA μ y hP.1)
      (hA ν _ hP.2.1) (hA μ _ hP.2.2.1) (hA ν y hP.1) (hD μ ν) (hD ν μ) hsN hn5
    have hreal := (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left hPU (Real.sqrt_nonneg N))
    rw [hpl]
    refine (hs_le_opNorm hN1 _).trans ?_
    calc ‖((plaq (MovedPlaquette.move U A' (a0 S)) μ ν y : GLN) : Mat) - 1‖
        = ‖(((plaq (MovedPlaquette.move U A' (a0 S)) μ ν y : GLN) : Mat) - ((plaq U μ ν y : GLN) : Mat)) +
            (((plaq U μ ν y : GLN) : Mat) - 1)‖ := by congr 1; abel
      _ ≤ 10 * n' * (a0 S / sp S.L S.k i) ^ 2 + Real.sqrt N * (t * (a0 S / sp S.L S.k i) ^ 2) :=
          (norm_add_le _ _).trans (add_le_add hmv hreal)
      _ = (Real.sqrt N * t + 10 * n') * (a0 S / sp S.L S.k i) ^ 2 := by ring

/-- **The hypothesis on the action terms of `VconsQ_layer`**: for a pair `(j, z)` of the old terms whose cube `X'` lies
in `Y^♯ ∩ Y^∼ ∩ Z`, the transports change the operator norm by a factor of at most `2`, and the plaquettes are at most
`α_a(a₀/a_j)²` with `α_a = L²(√N t + 10n')`, the cube lying in `Ω_{j−1}` (`cubeX_sub_omega`). -/
theorem layer_action_bounds {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hR : 27 ≤ S.R) (hML : S.L ^ 2 ≤ S.L ^ S.mM) (OD : OldTermData S n) {Ysh Yt Zq : Set (Tor (ellT S.L S.mT))}
    (U : Config N (SequenceAverages.N0 S)) (hUG : ∀ μ x, U μ x ∈ G.carrier) (A' : Form1 N (SequenceAverages.N0 S))
    {t n' : ℝ} (ht : 0 ≤ t) (hn' : 0 ≤ n') (hn88 : n' ≤ 1 / 88) (hsN : Real.sqrt N * t ≤ 1 / 512)
    (hn5 : n' ≤ 1 / 512) (hB : RetainedBaseFieldBounds (S := S) hG (fineSet S Yt) U t)
    (hb : ∀ x ∈ fineSet S Ysh, vectorBlockSpacing S x * ‖fun μ => A' μ x‖ +
      vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (aC S) U A' q x‖ ≤ n')
    (q : PairOn (N := N) S Zq) (Ux : SupportedConfig S (fineSet S Zq) N) (Ax : XBonds S Zq → Mat)
    (hUx : ∀ b, Ux b = U b.val.1 b.val.2) (hAx : ∀ b, Ax b = A' b.val.1 b.val.2)
    (hrep : ∀ b, q.1 b = expU ((Complex.I * aC S) • Ax b) * Ux b)
    {j : ℕ} {z : Site (SequenceAverages.N0 S)} (hτ : (OldTerm.pair j z).Mem OD)
    (hCY : DirectAction.cubeX S.L j z ⊆ fineSet S Ysh) (hCt : DirectAction.cubeX S.L j z ⊆ fineSet S Yt)
    (hCZ : DirectAction.cubeX S.L j z ⊆ fineSet S Zq) :
    (∀ μ y, y ∈ DirectAction.cubeX S.L j z → y + unit _ μ ∈ DirectAction.cubeX S.L j z →
      ∀ Z : Mat, ‖Ad (pairConfig S q μ y) Z‖ ≤ 2 * ‖Z‖) ∧
    ∀ μ ν y, μ ≠ ν → PlaqIn (DirectAction.cubeX S.L j z) μ ν y →
      hs (((plaq (pairConfig S q) μ ν y : GLN) : Mat) - 1) ≤
        (S.L : ℝ) ^ 2 * (Real.sqrt N * t + 10 * n') * (a0 S / ((S.L : ℝ) ^ j * a0 S)) ^ 2 := by
  have hj1 : 1 ≤ j := hτ.1
  have hjk : j - 1 ≤ S.k := by have := hτ.2.1; omega
  obtain ⟨hAd, hpl⟩ := action_cube_bounds hG S U hUG A' ht hn' hn88 hsN hn5 hB hb q Ux Ax hUx hAx hrep hjk hCY hCt
    hCZ fun y hy => cubeX_sub_omega S hn hR hML OD hτ hy
  refine ⟨hAd, fun μ ν y hμν hP => (hpl μ ν y hμν hP).trans (le_of_eq ?_)⟩
  -- `a_j = L a_{j−1}`
  have ha0 := a0_pos S
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hpow : (S.L : ℝ) ^ j = (S.L : ℝ) * (S.L : ℝ) ^ (j - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [WalkFamilies.sp_eq_a0 (j - 1), hpow]
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ (j - 1) := pow_pos hL0 _
  field_simp
