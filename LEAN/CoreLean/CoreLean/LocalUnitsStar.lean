module

public import CoreLean.LocalUnitsAverages
public import CoreLean.ConcreteAverageWeighted

@[expose] public section

/-! # `lem:local-units`(ii): the factor `Q^*h̄²_□`

BALABAN_CORE.tex, l. 10045: the local factors are bounded by the kernel bounds of the averages; `Q^*` is the transpose of
`Q` for the pairings `⟨·,·⟩` (at `a₀`) and `(·,·)_w`, so that its value at a fine bond `b` is a sum over the layer bonds
whose boxes contain `b`, of which there are at most `24` (`layerAveragesThrough_card_le`), each bounded through the row
estimate of `Q` (`lem:average-kernels`).

* The value of `Q^*ν` at a fine bond is read off from the pairing with the form `sgl` concentrated on that bond
  (`qstar_pair_sgl`, `QseqStar_entry`); `Q` of such a form vanishes at the layer bonds whose box does not contain the bond
  (`Qseq_sgl_off`). Hence the bound by the rows meeting the bond (`qseqStar_site_le_loc`), the locality, the covariance,
  and the holomorphy of `Q^*` on the data supported where those of `Q` hold (`QseqStar_congr_of`,
  `QseqStar_gauge_of`, `QseqStar_analyticAt`).
* `h̄_□(c) = h_□(c₋)` vanishes unless the initial site of `c` lies within `⅔s_j` of the centre of `□`; the boxes of such
  layer bonds lie within `3s_j` of the centre, so they meet no block of a point outside `□̃⁴` (`hWDir_initial_far`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators
open BlockFormDirichlet.LayerBump
open Classical

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "QQ" => SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat))
local notation "QS" => SequenceAverages.QseqStar S (fun _ => True) (fun W => LogM (W : Mat))

/-! ### The transpose of `Q` at one fine bond -/

section Transpose

variable [NeZero N]

/-- `(μ, ν)_w = Σ_c a_c⁴ tr μ(c)ν(c)`. -/
lemma pairLB_apply' (μ ν : SequenceIndex.LBond S → Mat) :
    SequenceIndex.pairLB S N μ ν = ∑ c, ((c.ac ^ 4 : ℝ) : ℂ) * ntr (μ c * ν c) := rfl

/-- The pairing with the form concentrated on one bond: `⟨sgl_{i,x}Z, A⟩ = a₀⁴ tr ZA_i(x)`. -/
lemma pairForm1_sgl (A : Form1 N (SequenceAverages.N0 S)) (i : Fin 4) (x : Fine) (Z : Mat) :
    ConcretePairing.pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (SFBounds.sgl S i x Z) A =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 4 * ntr (Z * A i x) := by
  rw [ConcretePairing.pairForm1_apply', Finset.sum_eq_single i]
  · rw [ConcretePairing.wpair_apply, Finset.sum_eq_single x]
    · simp [SFBounds.sgl]
    · intro z _ hz
      simp [SFBounds.sgl, hz, ntr]
    · simp
  · intro j _ hj
    simp [ConcretePairing.wpair_apply, SFBounds.sgl, hj, ntr]
  · simp

/-- **`Q^*` tested on one bond**: `a₀⁴ tr Z(Q^*μ)_i(x) = (μ, Q sgl_{i,x}Z)_w`. -/
lemma qstar_pair_sgl (U : Config N (SequenceAverages.N0 S)) (μ : SequenceIndex.LBond S → Mat) (i : Fin 4) (x : Fine)
    (Z : Mat) : ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 4 * ntr (Z * QS U μ i x) =
      SequenceIndex.pairLB S N μ (QQ U (SFBounds.sgl S i x Z)) := by
  rw [← pairForm1_sgl, ConcretePairing.pairForm1_symm, SequenceAverages.QseqStar_spec]

/-- **The entries of `Q^*μ`**: `(Q^*μ)_i(x)_{ab} = N a₀^{-4}(μ, Q sgl_{i,x}E_{ba})_w`. -/
lemma QseqStar_entry (U : Config N (SequenceAverages.N0 S)) (μ : SequenceIndex.LBond S → Mat) (i : Fin 4) (x : Fine)
    (a b : Fin N) : QS U μ i x a b = (N : ℂ) * ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 4)⁻¹ *
      SequenceIndex.pairLB S N μ (QQ U (SFBounds.sgl S i x (Matrix.single b a 1)))) := by
  rw [← qstar_pair_sgl, ntr, Matrix.trace_single_mul, one_smul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  field_simp

/-- `Σ_{b ∈ B}‖(sgl_{i,x}Z)(b)‖ = ‖Z‖` for a set of bonds containing `(x, i)`. -/
lemma sum_sgl_norm {B : Finset (Fine × Fin 4)} {i : Fin 4} {x : Fine} (Z : Mat) (h : (x, i) ∈ B) :
    ∑ b ∈ B, ‖SFBounds.sgl S i x Z b.2 b.1‖ = ‖Z‖ := by
  rw [Finset.sum_eq_single (x, i)]
  · simp [SFBounds.sgl]
  · intro b _ hb
    obtain ⟨z, j⟩ := b
    have hne : ¬ (j = i ∧ z = x) := fun ⟨h1, h2⟩ => hb (by rw [h1, h2])
    simp [SFBounds.sgl, hne]
  · intro h'
    exact absurd h h'

/-- **`Q` of a form on one bond vanishes at the layer bonds whose box does not contain the bond** (`Qat_congrB`). -/
lemma Qseq_sgl_off (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (c : SequenceIndex.LBond S) {i : Fin 4} {x : Fine} (Z : Mat)
    (h : (x, i) ∉ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2) : QQ U (SFBounds.sgl S i x Z) c = 0 := by
  rw [qseq_rowIndex S U _ c, SFBounds.Qat_congrB S hnn U (SFBounds.sgl S i x Z) 0 (rowIndex_mem S c) (fun b hb => ?_)]
  · rw [← qseq_rowIndex S U 0 c, map_zero]; rfl
  · obtain ⟨z, j⟩ := b
    have hne : ¬ (j = i ∧ z = x) := fun ⟨h1, h2⟩ => h (by rw [← h1, ← h2]; exact hb)
    simp [SFBounds.sgl, hne]

/-- `a_c = a₀L^{j(c)}`. -/
lemma ac_eq (c : SequenceIndex.LBond S) : c.ac = SequenceAverages.a0 S * (S.L : ℝ) ^ c.scale := by
  unfold SequenceIndex.LBond.ac SequenceIndex.LBond.scale sp
  ring

/-- **The transpose at one fine bond, bounded by the rows meeting it**: if the row estimate
`‖(QA)(c)‖ ≤ K a_c^{-4}a₀⁴ Σ_{b ∈ B_c}‖A(b)‖` holds at the layer bonds `c` whose box `B_c` contains `(x, i)` and at which
`μ` does not vanish, then `‖(Q^*μ)_i(x)‖ ≤ N K Σ_c ‖μ(c)‖` over the layer bonds whose box contains `(x, i)`. -/
theorem qseqStar_site_le_loc (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) {K : ℝ} (hK : 0 ≤ K) (μ : SequenceIndex.LBond S → Mat) (i : Fin 4)
    (x : Fine)
    (hRow : ∀ c : SequenceIndex.LBond S, (x, i) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2 → μ c ≠ 0 →
      ∀ A : Form1 N (SequenceAverages.N0 S), ‖SFBounds.Qat S U A (rowIndex S c)‖ ≤
        K * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * ∑ b ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2, ‖A b.2 b.1‖) :
    ‖QS U μ i x‖ ≤ (N : ℝ) * (K * ∑ c ∈ Finset.univ.filter
      (fun c : SequenceIndex.LBond S => (x, i) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2), ‖μ c‖) := by
  have hM : 0 ≤ ∑ c ∈ Finset.univ.filter
      (fun c : SequenceIndex.LBond S => (x, i) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2), ‖μ c‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have ha := SequenceAverages.a0_pos S
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have h := WalkLocal.pairForm1_single_weighted_norm_le S (QS U μ) i x (w := 1) (mul_nonneg hK hM) (fun Z => ?_)
  · rwa [one_mul] at h
  rw [one_mul, ConcretePairing.pairForm1_symm, SequenceAverages.QseqStar_spec, pairLB_apply']
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ c : SequenceIndex.LBond S, ‖((c.ac ^ 4 : ℝ) : ℂ) * ntr (μ c * QQ U (SFBounds.sgl S i x Z) c)‖ ≤
      if (x, i) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2 then
        SequenceAverages.a0 S ^ 4 * K * ‖Z‖ * ‖μ c‖ else 0 := by
    intro c
    split_ifs with hxi
    · by_cases hc : μ c = 0
      · rw [hc]
        simp only [zero_mul]
        simp only [ntr, Matrix.trace_zero, mul_zero, norm_zero]
        positivity
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg c.ac_pos.le _)]
        have hin : ‖ntr (μ c * QQ U (SFBounds.sgl S i x Z) c)‖ ≤ ‖μ c‖ * ‖QQ U (SFBounds.sgl S i x Z) c‖ :=
          (norm_ntr_mul_le _ _).trans (mul_le_mul (hs_le_opNorm (NeZero.pos N) _) (hs_le_opNorm (NeZero.pos N) _)
            (hs_nonneg _) (norm_nonneg _))
        have hrow := hRow c hxi hc (SFBounds.sgl S i x Z)
        rw [← qseq_rowIndex S U _ c, sum_sgl_norm Z hxi] at hrow
        have hLc : (0 : ℝ) < ((S.L : ℝ) ^ c.scale) ^ 4 := by positivity
        calc c.ac ^ 4 * ‖ntr (μ c * QQ U (SFBounds.sgl S i x Z) c)‖
            ≤ c.ac ^ 4 * (‖μ c‖ * (K * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * ‖Z‖)) :=
              mul_le_mul_of_nonneg_left (hin.trans (mul_le_mul_of_nonneg_left hrow (norm_nonneg _)))
                (pow_nonneg c.ac_pos.le _)
          _ = SequenceAverages.a0 S ^ 4 * K * ‖Z‖ * ‖μ c‖ := by
              rw [ac_eq, mul_pow]
              field_simp
    · rw [Qseq_sgl_off hnn U c Z hxi]
      simp [ntr]
  refine (Finset.sum_le_sum fun c _ => hterm c).trans_eq ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  ring

/-- **`Q^*μ` vanishes at a fine bond whose rows see no value of `μ`.** -/
lemma qseqStar_zero_of (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (μ : SequenceIndex.LBond S → Mat) (i : Fin 4) (x : Fine)
    (h : ∀ c : SequenceIndex.LBond S, (x, i) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2 → μ c = 0) :
    QS U μ i x = 0 := by
  have hb := qseqStar_site_le_loc hnn U (K := 0) le_rfl μ i x (fun c hc hμ => absurd (h c hc) hμ)
  rw [zero_mul, mul_zero] at hb
  exact norm_le_zero_iff.1 hb

/-- **`Q^*` reads `Q` at the layer bonds where the data do not vanish.** -/
lemma QseqStar_congr_of {U U' : Config N (SequenceAverages.N0 S)} (μ : SequenceIndex.LBond S → Mat)
    (h : ∀ c, μ c ≠ 0 → ∀ A, QQ U A c = QQ U' A c) : QS U μ = QS U' μ := by
  have hnd := ConcretePairing.pairForm1_nondegenerate (N := N) (n := SequenceAverages.N0 S)
    (SequenceAverages.a0_pos S)
  rw [← sub_eq_zero]
  refine hnd.1 _ fun A => ?_
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, SequenceAverages.QseqStar_spec, SequenceAverages.QseqStar_spec,
    pairLB_apply', pairLB_apply']
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : μ c = 0
  · simp [hc, ntr]
  · rw [h c hc A]

/-- **The covariance of `Q^*` on the data supported where `Q` is covariant**: if at every layer bond where `μ` does not
vanish the cone conditions hold at `U` and at `U^u`, then `Q^*(U^u)(Ad_{u_c}μ) = Ad_u Q^*(U)μ`. -/
lemma QseqStar_gauge_of (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (μ : SequenceIndex.LBond S → Mat)
    (hg : ∀ c : SequenceIndex.LBond S, μ c ≠ 0 →
      SFCov.QGood1 (hS S) S.mT S.k U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) ∧
        SFCov.QGood1 (hS S) S.mT S.k (U.gauge u) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)) :
    QS (U.gauge u) (fun c => Ad (SFCov.uC S u c) (μ c)) = AdF1 u (QS U μ) := by
  have hnd := ConcretePairing.pairForm1_nondegenerate (N := N) (n := SequenceAverages.N0 S)
    (SequenceAverages.a0_pos S)
  rw [← sub_eq_zero]
  refine hnd.1 _ fun A => ?_
  set A0 : Form1 N (SequenceAverages.N0 S) := fun ν x => Ad (u x)⁻¹ (A ν x)
  have hA : A = AdF1 u A0 := by
    funext ν x; simp only [AdF1, A0]; rw [← Ad_mul, mul_inv_cancel, Ad_one]
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, SequenceAverages.QseqStar_spec, hA]
  have hQ : SequenceIndex.pairLB S N (fun c => Ad (SFCov.uC S u c) (μ c)) (QQ (U.gauge u) (AdF1 u A0)) =
      SequenceIndex.pairLB S N (fun c => Ad (SFCov.uC S u c) (μ c)) (fun c => Ad (SFCov.uC S u c) (QQ U A0 c)) := by
    rw [pairLB_apply', pairLB_apply']
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : μ c = 0
    · simp [hc, Ad, ntr]
    · rw [SFCov.Qseq_gauge_chart S U u (fun l _ => hnn l) A0 c (hg c hc).1 (hg c hc).2]
  rw [hQ]
  simp only [SequenceIndex.pairLB, CriticalConcrete.pairF]
  rw [SFCov.wpair_Ad, ← CriticalConcrete.pairF, ← SequenceIndex.pairLB, ← SequenceAverages.QseqStar_spec]
  simp only [ConcretePairing.pairForm1_apply']
  refine Finset.sum_congr rfl fun ν _ => ?_
  exact (SFCov.wpair_Ad _ (fun x => u x) _ _).symm

/-- The pairing `(μ, Q(U_p)A)_w` is holomorphic in `p` where `Q(U_p)A` is at the layer bonds with `μ ≠ 0`. -/
lemma pairLB_Qseq_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Uf : E → Config N (SequenceAverages.N0 S)) {p₀ : E} (μ : SequenceIndex.LBond S → Mat)
    (hQ : ∀ c, μ c ≠ 0 → ∀ A, AnalyticAt ℂ (fun p => QQ (Uf p) A c) p₀) (A : Form1 N (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun p => SequenceIndex.pairLB S N μ (QQ (Uf p) A)) p₀ := by
  simp only [pairLB_apply']
  refine Finset.analyticAt_fun_sum _ fun c _ => ?_
  by_cases hc : μ c = 0
  · have e : ∀ p, ((c.ac ^ 4 : ℝ) : ℂ) * ntr (μ c * QQ (Uf p) A c) = 0 := fun p => by simp [hc, ntr]
    simp only [e]
    exact analyticAt_const
  · have e : ∀ p, ntr (μ c * QQ (Uf p) A c) = ntrL (μ c * QQ (Uf p) A c) := fun p => (ntrL_apply _).symm
    simp only [e]
    have h1 : AnalyticAt ℂ (fun p => μ c * QQ (Uf p) A c) p₀ := analyticAt_const.mul (hQ c hc A)
    have h2 : AnalyticAt ℂ (fun p => ntrL (N := N) (μ c * QQ (Uf p) A c)) p₀ :=
      (ntrL (N := N)).analyticAt _ |>.comp h1
    exact analyticAt_const.mul h2

omit [NeZero N] in
/-- A matrix with the entries `f a b` is `Σ_{a,b} f a b E_{ab}`. -/
lemma mat_eq_sum_entries (Y : Mat) (f : Fin N → Fin N → ℂ) (hf : ∀ a b, Y a b = f a b) :
    Y = ∑ a, ∑ b, f a b • Matrix.single a b (1 : ℂ) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_single, smul_eq_mul, mul_one, hf]

omit [NeZero N] in
/-- A matrix-valued function whose entries are holomorphic is holomorphic. -/
lemma analyticAt_sum_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p₀ : E}
    (f : Fin N → Fin N → E → ℂ) (hf : ∀ a b, AnalyticAt ℂ (f a b) p₀) :
    AnalyticAt ℂ (fun p => ∑ a, ∑ b, f a b p • Matrix.single a b (1 : ℂ)) p₀ := by
  refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b _ => ?_
  exact (hf a b).smul analyticAt_const

/-- **The holomorphy of `Q^*` on the data supported where `Q` is holomorphic**: the entries of `Q^*μ` are the pairings
`(μ, Q sgl_{i,x}E_{ba})_w` (`QseqStar_entry`), finite sums of the values of `Q` at the layer bonds where `μ ≠ 0`. -/
lemma QseqStar_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Uf : E → Config N (SequenceAverages.N0 S)) {p₀ : E} (μ : SequenceIndex.LBond S → Mat)
    (hQ : ∀ c, μ c ≠ 0 → ∀ A, AnalyticAt ℂ (fun p => QQ (Uf p) A c) p₀) :
    AnalyticAt ℂ (fun p => QS (Uf p) μ) p₀ := by
  refine AnalyticAt.pi fun i => AnalyticAt.pi fun x => ?_
  let F : Fin N → Fin N → E → ℂ := fun a b p => (N : ℂ) * ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 4)⁻¹ *
    SequenceIndex.pairLB S N μ (QQ (Uf p) (SFBounds.sgl S i x (Matrix.single b a 1))))
  have e : (fun p => QS (Uf p) μ i x) = fun p => ∑ a, ∑ b, F a b p • Matrix.single a b (1 : ℂ) :=
    funext fun p => mat_eq_sum_entries _ (fun a b => F a b p) fun a b => QseqStar_entry (Uf p) μ i x a b
  rw [e]
  exact analyticAt_sum_single F fun a b =>
    analyticAt_const.mul (analyticAt_const.mul (pairLB_Qseq_analyticAt Uf μ hQ _))

end Transpose

/-! ### The geometry of `h̄_□` -/

/-- `h̄²_□(c) = h_□(c₋)²`. -/
abbrev hbar2D (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR) : SequenceIndex.LBond S → ℂ :=
  fun c => (((hWDir S hM hR hD q (initialFine S c)) ^ 2 : ℝ) : ℂ)

/-- **The boxes of the layer bonds where `h̄_□` does not vanish meet no block of a point outside `□̃⁴`**: the initial site
lies within `⅔s_j` of the centre, the box within `2a_n ≤ 2s_j` of it (`n ≤ j + 2`), so a site `x` of the box lies within
`3s_j` of the centre; then `j(x) ≤ j + 1`, and the centre `y` of the block of `x` lies within `a_{j(x)} ≤ s_j` of `x`,
hence in `□̃⁴`. -/
lemma hWDir_initial_far (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hmM : 2 ≤ S.mM) (y : WalkLocal.Bp S) (hy : y.1 ∉ enl q 4) {x : Fine}
    (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) (c : SequenceIndex.LBond S)
    (hxc : x ∈ SFBounds.Xc S c.scale (initialFine S c) c.1.2.2) : hWDir S hM hR hD q (initialFine S c) = 0 := by
  by_contra h0
  have hs := sM_pos (S := S) q.1
  have hzc := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hsc0 : S.toDomSeq.sc (initialFine S c) ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hsc := layer_scale hRM c
  have han := pow_a0_le_sM (S := S) (n := c.scale) (j := q.1) (by omega) hmM
  have hdx := dist_Xc_le c hxc
  have hxc' : dist (S.ef x) (cubeC hM hR (q := q)) < 3 * sM S q.1 := by
    have := dist_triangle (S.ef x) (S.ef (initialFine S c)) (cubeC hM hR (q := q))
    linarith
  have hscx : S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hscy : S.toDomSeq.sc x = S.toDomSeq.sc y.1 := SFBounds.sc_of_mem_blk S y.2 hx
  have hay := pow_a0_le_sM (S := S) (n := S.toDomSeq.sc y.1) (j := q.1) (by omega) hmM
  have hd1 := SFBounds.dinf_lt_of_blk S hx
  have hxy : dist (S.ef x) (S.ef y.1) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 * SequenceAverages.a0 S := by
    rw [dist_eq_norm]
    show ‖emb S.L S.k S.mT x - emb S.L S.k S.mT y.1‖ < _
    rw [norm_emb_sub S.Lpos (N0_eq S)]
    exact mul_lt_mul_of_pos_right hd1 (eta_pos S.Lpos)
  apply hy
  show dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
  have := dist_triangle (S.ef y.1) (S.ef x) (cubeC hM hR (q := q))
  rw [dist_comm] at hxy
  push_cast
  linarith

/-- Where `h̄²_□ν` does not vanish, `h_□(c₋) ≠ 0`. -/
lemma hWDir_ne_of_mulW (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR) {ν : SequenceIndex.LBond S → Mat}
    {c : SequenceIndex.LBond S} (h : ConcretePairing.mulW (hbar2D hD q) ν c ≠ 0) :
    hWDir S hM hR hD q (initialFine S c) ≠ 0 := by
  intro h0
  apply h
  show hbar2D hD q c • ν c = 0
  simp [hbar2D, h0]

/-- `u_c = u(c₋)` at a layer bond. -/
lemma uC_initialFine (u : Fine → GLN) (c : SequenceIndex.LBond S) : SFCov.uC S u c = u (initialFine S c) := by
  show u (SFCov.ups _ _ _ _ (crd S c.1.1 c.1.2.1)) = u (initialFine S c)
  have hcrd : crd S c.1.1 c.1.2.1 = crd S c.scale (S.ef (initialFine S c)) := by rw [ef_initialFine]; rfl
  rw [hcrd]
  exact congrArg u (ups_crd_ef S (j := c.scale) c.property.1 (initialFine_inLat S c))

/-- **`Q` at a layer bond whose initial block centre lies in `□̃⁴` reads the configuration on `□̃⁹`** (`layer_near`,
`coneB_Xc`, `Qcomp_local`). -/
lemma Qseq_local_near [NeZero N] (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hmM : 2 ≤ S.mM) (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) {Φ Φ' : Quad S N}
    (hEq : Φ.EqOn Φ' (enl q 9)) (c : SequenceIndex.LBond S) (hy4 : (WalkLocal.layerInitialCenter c).1 ∈ enl q 4)
    (A : Form1 N (SequenceAverages.N0 S)) : QQ Φ.U A c = QQ Φ'.U A c := by
  have hball := (layer_near hD hq hRM hmM c hy4).2
  rw [SequenceAverages.Qseq_apply, SequenceAverages.Qseq_apply]
  have hcrd : crd S c.1.1 c.1.2.1 = crd S c.scale (S.ef (initialFine S c)) := by rw [ef_initialFine]; rfl
  rw [hcrd]
  refine SFLocality.Qcomp_local hnn Φ.U Φ'.U _ c.scale c.1.2.2 _
    (SFBounds.coneB_Xc S hnn (rowIndex_mem S c) fun ν z h1 h2 => ?_)
  have hz9 := hball z ((dist_Xc_le c h1).trans (le_of_eq (by rfl)))
  have hz9' := hball _ ((dist_Xc_le c h2).trans (le_of_eq (by rfl)))
  exact (hEq.2.1 ν z hz9 hz9').1

/-! ### The local factor `Q^*h̄²_□` -/

section QsbFactor

variable [NeZero N] (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR)

/-- **(W1), reading**: `Q^*h̄²_□ν` depends on `ν` at the layer bonds with the initial site in `□̃⁴` only. -/
lemma Qsbfac_reads (U : Config N (SequenceAverages.N0 S)) (ν : SequenceIndex.LBond S → Mat) :
    QS U (ConcretePairing.mulW (hbar2D hD q) ν) =
      QS U (ConcretePairing.mulW (hbar2D hD q) (fun c => if initialFine S c ∈ enl q 4 then ν c else 0)) := by
  have e : ConcretePairing.mulW (hbar2D hD q) ν =
      ConcretePairing.mulW (hbar2D hD q) (fun c => if initialFine S c ∈ enl q 4 then ν c else 0) := by
    funext c
    show hbar2D hD q c • ν c = hbar2D hD q c • (if initialFine S c ∈ enl q 4 then ν c else 0)
    split_ifs with hx
    · rfl
    · simp [hbar2D, hWDir_zero_of_not_mem hD hx]
  rw [e]

/-- **(W1), vanishing**: the source norm of `Q^*h̄²_□ν` vanishes at the points outside `□̃⁴` (`hWDir_initial_far`). -/
lemma Qsbfac_van (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (ν : SequenceIndex.LBond S → Mat) (y : WalkLocal.Bp S)
    (hy : y.1 ∉ enl q 4) :
    WalkLocal.retainedBlockNorm U 0 (.source 4) (QS U (ConcretePairing.mulW (hbar2D hD q) ν)) y = 0 := by
  refine le_antisymm (blk_source_le_of U 0 _ y le_rfl fun x hx => ?_) (source_nonneg U 0 _ y)
  have hz : ∀ i, QS U (ConcretePairing.mulW (hbar2D hD q) ν) i x = 0 := fun i =>
    qseqStar_zero_of hnn U _ i x fun c hc => by
      show hbar2D hD q c • ν c = 0
      simp [hbar2D, hWDir_initial_far hD hq hRM hmM y hy hx c (Finset.mem_filter.1 hc).2.1]
  have e : (fun i => QS U (ConcretePairing.mulW (hbar2D hD q) ν) i x) = 0 := funext hz
  rw [e, norm_zero]

/-- **(W1), the bound at a site**: `‖(Q^*h̄²_□ν)_i(x)‖ ≤ 48NM` for `x` in the block of `y`, if `‖ν(c)‖ ≤ M` at the layer
bonds with `c₋ ∈ □̃⁴` and `d_F(y, c₋) ≤ 16L + 4`, given the row estimates of `Q` at these layer bonds. -/
lemma Qsbfac_site_le (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR1 : 1 ≤ S.R * S.L ^ S.mM)
    (U : Config N (SequenceAverages.N0 S))
    (hQb : ∀ c : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c).1 ∈ enl q 4 →
      ∀ A : Form1 N (SequenceAverages.N0 S), ‖SFBounds.Qat S U A (rowIndex S c)‖ ≤
        2 * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * ∑ b ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2, ‖A b.2 b.1‖)
    (ν : SequenceIndex.LBond S → Mat) (y : WalkLocal.Bp S) {x : Fine}
    (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) (i : Fin 4) {M : ℝ} (hM0 : 0 ≤ M)
    (hMb : ∀ c : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c).1 ∈ enl q 4 →
      S.dF y.1 (WalkLocal.layerInitialCenter c).1 ≤ 16 * S.L + 4 → ‖ν c‖ ≤ M) :
    ‖QS U (ConcretePairing.mulW (hbar2D hD q) ν) i x‖ ≤ 48 * (N : ℝ) * M := by
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
    linarith
  have hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM := by exact_mod_cast hRM2
  have hnear : ∀ c : SequenceIndex.LBond S, ConcretePairing.mulW (hbar2D hD q) ν c ≠ 0 →
      (WalkLocal.layerInitialCenter c).1 ∈ enl q 4 :=
    fun c hc => bc_mem_enl4 hD hq (hWDir_ne_of_mulW hD q hc)
  have key := qseqStar_site_le_loc hnn U (K := 2) (by norm_num) (ConcretePairing.mulW (hbar2D hD q) ν) i x
    (fun c _ hc A => hQb c (hnear c hc) A)
  have hbc : SmallFieldBlocks.bc S.toDomSeq x = y.1 := WalkLocal.bc_of_mem_blk S.toDomSeq y.2 hx
  have hterm : ∀ c ∈ Finset.univ.filter
      (fun c : SequenceIndex.LBond S => (x, i) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2),
      ‖ConcretePairing.mulW (hbar2D hD q) ν c‖ ≤ M := by
    intro c hc
    have hxc : x ∈ SFBounds.Xc S c.scale (initialFine S c) c.1.2.2 :=
      (Finset.mem_filter.1 (Finset.mem_filter.1 hc).2).2.1
    by_cases h0 : ConcretePairing.mulW (hbar2D hD q) ν c = 0
    · rw [h0, norm_zero]; exact hM0
    · have hy'4 := hnear c h0
      have hdF : S.dF y.1 (WalkLocal.layerInitialCenter c).1 ≤ 16 * S.L + 4 := by
        have t1 := S.dF_triangle y.1 x (WalkLocal.layerInitialCenter c).1
        have t2 := S.dF_triangle x (initialFine S c) (WalkLocal.layerInitialCenter c).1
        have e1 : S.dF y.1 x ≤ 2 := by
          have := SFBounds.dF_bc_le S x
          rw [hbc] at this
          rw [S.dF_comm]; exact this
        have e2 := SFBounds.Xc_dF S hRM hR1 (rowIndex_mem S c) hxc (initialFine_mem_Xc c)
        have e3 : S.dF (initialFine S c) (WalkLocal.layerInitialCenter c).1 ≤ 2 := SFBounds.dF_bc_le S _
        linarith
      have hh := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S (initialFine S c))
      have hh1 : hWDir S hM hR hD q (initialFine S c) ^ 2 ≤ 1 := pow_le_one₀ hh.1 hh.2
      have hμν : ‖ConcretePairing.mulW (hbar2D hD q) ν c‖ ≤ ‖ν c‖ := by
        show ‖hbar2D hD q c • ν c‖ ≤ _
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_right hh1 (norm_nonneg _)).trans_eq (one_mul _)
      exact hμν.trans (hMb c hy'4 hdF)
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul] at hsum
  have hcard : ((Finset.univ.filter (fun c : SequenceIndex.LBond S =>
      (x, i) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2)).card : ℝ) ≤ 24 := by
    have hsub : Finset.univ.filter (fun c : SequenceIndex.LBond S =>
        (x, i) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2) ⊆ WalkLocal.layerAveragesThrough S x i :=
      fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (WalkLocal.layerAveragesThrough_card_le S hRMn x i)
  refine key.trans ?_
  calc (N : ℝ) * (2 * ∑ c ∈ Finset.univ.filter (fun c : SequenceIndex.LBond S =>
        (x, i) ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2), ‖ConcretePairing.mulW (hbar2D hD q) ν c‖)
      ≤ (N : ℝ) * (2 * (24 * M)) := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_right hcard hM0)
    _ = 48 * (N : ℝ) * M := by ring

/-- **(W2), locality**: `Q^*h̄²_□` reads the configuration on `□̃⁹` only (`Qseq_local_near`). -/
lemma Qsbfac_loc (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) {Φ Φ' : Quad S N}
    (hEq : Φ.EqOn Φ' (enl q 9)) :
    QS Φ.U ∘ₗ ConcretePairing.mulW (hbar2D hD q) = QS Φ'.U ∘ₗ ConcretePairing.mulW (hbar2D hD q) :=
  LinearMap.ext fun ν => by
    show QS Φ.U (ConcretePairing.mulW (hbar2D hD q) ν) = QS Φ'.U (ConcretePairing.mulW (hbar2D hD q) ν)
    exact QseqStar_congr_of (U := Φ.U) (U' := Φ'.U) (ConcretePairing.mulW (hbar2D hD q) ν) fun c hc A =>
      Qseq_local_near hD hq hRM hmM hnn hEq c (bc_mem_enl4 hD hq (hWDir_ne_of_mulW hD q hc)) A

/-- **(W3), holomorphy**: `v ↦ Q^*(U_v)h̄²_□` is holomorphic where the cone conditions hold at the layer bonds with
`c₋ ∈ □̃⁴` (`QseqStar_analyticAt`, `Qcomp_analyticAt_active`). -/
lemma Qsbfac_holo (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    (hQG : ∀ c : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c).1 ∈ enl q 4 →
      SFCov.QGood1 (hS S) S.mT S.k (Quad.move U v).U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)) :
    AnalyticAt ℂ (fun v' => LinearMap.toContinuousLinearMap
      (QS (Quad.move U v').U ∘ₗ ConcretePairing.mulW (hbar2D hD q))) v := by
  refine WalkLocal.triple_linear_family_analyticAt fun ν => ?_
  show AnalyticAt ℂ (fun v' => QS (Quad.move U v').U (ConcretePairing.mulW (hbar2D hD q) ν)) v
  refine QseqStar_analyticAt (fun v' => (Quad.move U v').U) _ fun c hc A => ?_
  have hy4 := bc_mem_enl4 hD hq (hWDir_ne_of_mulW hD q hc)
  simp only [SequenceAverages.Qseq_apply]
  exact SFAnalytic.Qcomp_analyticAt_active (fun v' => (Quad.move U v').U) (move_val_analyticAt U v)
    (fun l _ => hnn l) _ c.1.1 c.property.1 c.1.2.2 _ (hQG c hy4)

/-- **(W2), covariance**: `Q^*(U^u)h̄²_□(Ad_{u(c₋)}ν) = Ad_u Q^*(U)h̄²_□ν` where the cone conditions hold at `U` and
`U^u` at the layer bonds with `c₋ ∈ □̃⁴` (`QseqStar_gauge_of`, `u_c = u(c₋)`). -/
lemma Qsbfac_cov (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (U : Config N (SequenceAverages.N0 S))
    (u : Fine → GLN)
    (hg : ∀ c : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c).1 ∈ enl q 4 →
      SFCov.QGood1 (hS S) S.mT S.k U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (hg' : ∀ c : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c).1 ∈ enl q 4 →
      SFCov.QGood1 (hS S) S.mT S.k (U.gauge u) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (ν : SequenceIndex.LBond S → Mat) :
    QS (U.gauge u) (ConcretePairing.mulW (hbar2D hD q) (fun c => Ad (u (initialFine S c)) (ν c))) =
      AdF1 u (QS U (ConcretePairing.mulW (hbar2D hD q) ν)) := by
  have e : ConcretePairing.mulW (hbar2D hD q) (fun c => Ad (u (initialFine S c)) (ν c)) =
      fun c => Ad (SFCov.uC S u c) (ConcretePairing.mulW (hbar2D hD q) ν c) := by
    funext c
    show hbar2D hD q c • Ad (u (initialFine S c)) (ν c) = Ad (SFCov.uC S u c) (hbar2D hD q c • ν c)
    rw [Ad_smul, uC_initialFine]
  rw [e]
  exact QseqStar_gauge_of U u hnn _ fun c hc =>
    ⟨hg c (bc_mem_enl4 hD hq (hWDir_ne_of_mulW hD q hc)), hg' c (bc_mem_enl4 hD hq (hWDir_ne_of_mulW hD q hc))⟩

end QsbFactor

/-- **The family `Q^*h̄²_□`** (`lem:local-units`(ii), sixth factor): with the walks `(□)`, on `𝔔_u`, a family of walk
terms from data to sources with the constants `(e^{δD₀}·48N, 0, δ)`, `D₀ = 16L + 4`, given at the quadruples of
`𝔔_u(□)` the kernel bound of `lem:average-kernels` and the cone conditions at the layer bonds whose initial block centre
lies in `□̃⁴` (as for `Qfac_family`): `‖(Q^*μ)_i(x)‖ ≤ 2N Σ_c‖μ(c)‖` over the at most `24` layer bonds whose box contains
`(x, i)` (`qseqStar_site_le_loc`, `layerAveragesThrough_card_le`), `‖h̄²ν(c)‖ ≤ ‖ν(c)‖ ≤ [ν]_{c₋}`, and `c₋` lies within
`d_F ≤ 2 + 16L + 2` of the centre `y` of the block of `x` (`dF_bc_le`, `Xc_dF`). -/
theorem Qsbfac_family [NeZero N] (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) {G : GaugeGroup N} {ccube : ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR1 : 1 ≤ S.R * S.L ^ S.mM) (hmM : 2 ≤ S.mM)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)])
    (hQb : ∀ (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (Φ : Quad S N),
      Φ ∈ QSmall G ccube 9 q.1 → ∀ c : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c).1 ∈ enl q.1 4 →
        ∀ A : Form1 N (SequenceAverages.N0 S), ‖SFBounds.Qat S Φ.U A (rowIndex S c)‖ ≤
          2 * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * ∑ b ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2, ‖A b.2 b.1‖)
    (hQG : ∀ (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (Φ : Quad S N),
      Φ ∈ QSmall G ccube 9 q.1 → ∀ c : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c).1 ∈ enl q.1 4 →
        SFCov.QGood1 (hS S) S.mT S.k Φ.U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)) :
    IsWalkFamily G (dataKind S) sourceKind1 (Qu (hM := hM) (hR := hR) G ccube)
      (Real.exp (δ * (16 * S.L + 4)) * (48 * (N : ℝ))) 0 δ ω
      (fun _ => Real.exp (δ * (16 * S.L + 4)) * (48 * (N : ℝ)))
      (fun q Φ => LinearMap.toContinuousLinearMap (QS Φ.U ∘ₗ ConcretePairing.mulW (hbar2D hD q.1))) := by
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
    linarith
  have hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM := by exact_mod_cast hRM2
  have hb0 : (0 : ℝ) ≤ 48 * (N : ℝ) := by positivity
  have hdn : ∀ (U : Config N (SequenceAverages.N0 S)) (ν : SequenceIndex.LBond S → Mat) (y : WalkLocal.Bp S),
      0 ≤ (dataKind S).blk U ν y := fun U ν y => Real.sSup_nonneg fun t ⟨c, _, ht⟩ => ht ▸ norm_nonneg _
  refine oneCube_family_near (dataKind S) sourceKind1 _ Subtype.val Subtype.val_injective ω hω _ hb0 0 hδ
    hdn (fun q Φ _ ν => ?_) (fun q Φ _ ν y hy => ?_)
    (fun q Φ hΦ ν y hy M hMb => ?_) (fun q Φ Φ' hEq => ?_) (fun q U v hΦ => ?_) (fun q Φ u _ hΦ hΦ' ν => ?_)
  · exact Qsbfac_reads hD q.1 Φ.U ν
  · exact Qsbfac_van hD q.1 q.2 hnn hRM2 hmM Φ.U ν y hy
  · rw [zpow_zero, mul_one]
    have hQs := qsmall_of_adm hΦ
    have hy9 : y.1 ∈ enl q.1 9 := (near_facts hD q.2 y.2 hy).2.1 y.1 (by simp [Blocks.dinf, Blocks.cd_zero])
    have hM0 : 0 ≤ M := (hdn Φ.U ν y).trans (hMb y hy ((dist_single_self (hω q) hy9).trans (by positivity)))
    refine blk_source_le_of Φ.U 0 _ y (by positivity) fun x hx => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine Qsbfac_site_le hD q.1 q.2 hnn hRM hR1 Φ.U (hQb q Φ hQs) ν y hx i hM0 fun c hc4 hdF => ?_
    have hbdd : BddAbove {t | ∃ c' : SequenceIndex.LBond S,
        WalkLocal.layerInitialCenter c' = WalkLocal.layerInitialCenter c ∧ t = ‖ν c'‖} := by
      refine ((Set.finite_range fun c' => ‖ν c'‖).subset fun t ht => ?_).bddAbove
      obtain ⟨c', _, ht'⟩ := ht
      exact ⟨c', ht'.symm⟩
    have hνc : ‖ν c‖ ≤ (dataKind S).blk Φ.U ν (WalkLocal.layerInitialCenter c) := le_csSup hbdd ⟨c, rfl, rfl⟩
    exact hνc.trans (hMb _ hc4 ((dist_single_le (hω q) hy9 _).trans hdF))
  · show LinearMap.toContinuousLinearMap (QS Φ.U ∘ₗ ConcretePairing.mulW (hbar2D hD q.1)) =
      LinearMap.toContinuousLinearMap (QS Φ'.U ∘ₗ ConcretePairing.mulW (hbar2D hD q.1))
    rw [Qsbfac_loc hD q.1 q.2 hRM2 hmM hnn hEq]
  · exact Qsbfac_holo hD q.1 q.2 hnn U v fun c hc => hQG q _ (qsmall_of_adm hΦ) c hc
  · exact Qsbfac_cov hD q.1 q.2 hnn Φ.U u (fun c hc => hQG q Φ (qsmall_of_adm hΦ) c hc)
      (fun c hc => hQG q (Φ.gauge u) (qsmall_of_adm hΦ') c hc) ν

end WalkFamilies
end CoreLean

end
