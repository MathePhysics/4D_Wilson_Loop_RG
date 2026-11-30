/-
`thm:small-field`(i), the reality of `T(𝐔)` at a real small field: for a `1`-form `J` with values in `𝔤`,
`⟨J, T(𝐔)J⟩` is real (BALABAN_CORE.tex, the conclusion of `lem:sf-vector-decay`: "the configuration is a gauge field,
whose transports and averages lie in `G`, so that `Δ_𝖺(𝐔)` preserves the forms with values in `𝔤`").

* `ntr_herm_im`, `ntr_skew_re`: `tr HK` is real and `tr KH` is imaginary for hermitian `H`, `K` and skew `K`;
* `Ad_herm`, `reW_herm`, `imW_herm`, `Dfw1_herm`, `Dbw1_herm`, `D1_herm`, `Ds1_herm`, `pexp_herm`, `commP_skew`;
* `hessTerm_im`, `hessForm_im`: the form `β(A, A)` of `eq:hessian-form` is real at a gauge field for hermitian `A`;
* `pair0_herm_im`, `pair2_herm_im`;
* `Pop_cstar`: `P` of the fine model commutes with `λ ↦ λ^*` for unitary links and transports (the proof of
  `Pop_cstar_triv` with `QpStar_cstar`, `avgW_cstar`, `Gp'_cstar`).
-/
import CoreLean.SFQReal

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity SFLocal
  SequenceOperators CompressedInverse ConcretePairing PartitionUnity

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `tr HK` is real for hermitian `H`, `K`. -/
lemma ntr_herm_im {H K : Mat} (hH : Hᴴ = H) (hK : Kᴴ = K) : (ntr (H * K)).im = 0 := by
  have h := ntr_conj_mul H K
  rw [hH, hK] at h
  exact Complex.conj_eq_iff_im.1 h.symm

/-- `tr KH` is imaginary for skew `K` and hermitian `H`. -/
lemma ntr_skew_re {K H : Mat} (hK : Kᴴ = -K) (hH : Hᴴ = H) : (ntr (K * H)).re = 0 := by
  have h := ntr_conj_mul K H
  rw [hK, hH, neg_mul, ntr_neg] at h
  have h2 := congrArg Complex.re h
  rw [Complex.neg_re, Complex.conj_re] at h2
  linarith

lemma Ad_herm {W : GLN} (hW : (W : Mat) ∈ unitaryGroup (Fin N) ℂ) {X : Mat} (hX : Xᴴ = X) : (Ad W X)ᴴ = Ad W X := by
  rw [Ad_conjTranspose hW, hX]

lemma inv_unitary {W : GLN} (hW : (W : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    ((W⁻¹ : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := by
  rw [inv_coe_unitary hW, ← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hW

lemma reW_herm {W : GLN} (hW : (W : Mat) ∈ unitaryGroup (Fin N) ℂ) : (reW W)ᴴ = reW W := by
  unfold reW
  rw [inv_coe_unitary hW, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
  simp only [one_div, star_inv₀, Complex.star_def, map_ofNat]
  rw [add_comm]

lemma imW_herm {W : GLN} (hW : (W : Mat) ∈ unitaryGroup (Fin N) ℂ) : (imW W)ᴴ = imW W := by
  unfold imW
  rw [inv_coe_unitary hW, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  have e : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I)) := by
    simp only [one_div, star_inv₀, star_mul', Complex.star_def, Complex.conj_I, map_ofNat]
    field_simp
  rw [e, neg_smul, ← smul_neg, neg_sub]

lemma Dfw1_herm {U : Config N n} (hU : U.IsGaugeField) {f : Site n → Mat} (hf : ∀ x, (f x)ᴴ = f x) (μ : Fin 4)
    (x : Site n) : (Dfw 1 U μ f x)ᴴ = Dfw 1 U μ f x := by
  simp only [Dfw, inv_one, one_smul, conjTranspose_sub, Ad_herm (hU μ x) (hf _), hf]

lemma Dbw1_herm {U : Config N n} (hU : U.IsGaugeField) {f : Site n → Mat} (hf : ∀ x, (f x)ᴴ = f x) (μ : Fin 4)
    (x : Site n) : (Dbw 1 U μ f x)ᴴ = Dbw 1 U μ f x := by
  have hv : U.val ⟨x, μ, false⟩ = (U μ (x - unit n μ))⁻¹ := rfl
  simp only [Dbw, inv_one, one_smul, conjTranspose_sub, hv, Ad_herm (inv_unitary (hU μ _)) (hf _), hf]

lemma D1_herm {U : Config N n} (hU : U.IsGaugeField) {A : Form1 N n} (hA : ∀ μ x, (A μ x)ᴴ = A μ x)
    (μ ν : Fin 4) (x : Site n) : (D1 1 U A μ ν x)ᴴ = D1 1 U A μ ν x := by
  simp only [D1, conjTranspose_sub, Dfw1_herm hU (hA _)]

lemma Ds1_herm {U : Config N n} (hU : U.IsGaugeField) {A : Form1 N n} (hA : ∀ μ x, (A μ x)ᴴ = A μ x)
    (x : Site n) : (Ds1 1 U A x)ᴴ = Ds1 1 U A x := by
  simp only [Ds1, conjTranspose_sum, Dbw1_herm hU (hA _)]

lemma pexp_herm {U : Config N n} (hU : U.IsGaugeField) {A : Form1 N n} (hA : ∀ μ x, (A μ x)ᴴ = A μ x)
    (μ ν : Fin 4) (x : Site n) (k : Fin 4) : (pexp A U μ ν x k)ᴴ = pexp A U μ ν x k := by
  fin_cases k
  · exact hA _ _
  · exact Ad_herm (hU _ _) (hA _ _)
  · exact Ad_herm (hU _ _) (by rw [conjTranspose_neg, hA])
  · show (-A ν x)ᴴ = -A ν x
    rw [conjTranspose_neg, hA]

lemma commP_skew {B : Fin 4 → Mat} (hB : ∀ k, (B k)ᴴ = B k) : (commP B)ᴴ = -commP B := by
  simp only [commP, conjTranspose_add, conjTranspose_sub, conjTranspose_mul, hB]
  abel

lemma plaq_unitary {U : Config N n} (hU : U.IsGaugeField) (μ ν : Fin 4) (x : Site n) :
    ((plaq U μ ν x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ :=
  RelativeAverage.hol_unitary' U hU _

/-- **The summand of `β(A, A)` is real** at a gauge field for hermitian `A`. -/
lemma hessTerm_im {U : Config N n} (hU : U.IsGaugeField) {A : Form1 N n} (hA : ∀ μ x, (A μ x)ᴴ = A μ x)
    (μ ν : Fin 4) (x : Site n) : (hessTerm 1 A U μ ν x).im = 0 := by
  unfold hessTerm
  have h1 : (ntr (D1 1 U A μ ν x ^ 2 * (reW (plaq U μ ν x) - 1))).im = 0 := by
    refine ntr_herm_im ?_ ?_
    · rw [sq, conjTranspose_mul, D1_herm hU hA]
    · rw [conjTranspose_sub, reW_herm (plaq_unitary hU μ ν x), conjTranspose_one]
  have h2 : (ntr (commP (pexp A U μ ν x) * imW (plaq U μ ν x))).re = 0 :=
    ntr_skew_re (commP_skew (pexp_herm hU hA μ ν x)) (imW_herm (plaq_unitary hU μ ν x))
  simp only [one_pow, one_mul, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, h1, h2,
    Complex.mul_re, Complex.one_re, Complex.one_im]
  ring

lemma hessForm_im {U : Config N n} (hU : U.IsGaugeField) {A : Form1 N n} (hA : ∀ μ x, (A μ x)ᴴ = A μ x) :
    (hessForm 1 A U).im = 0 := by
  unfold hessForm
  simp only [Complex.im_sum]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
  split_ifs
  · exact hessTerm_im hU hA μ ν x
  · rfl

lemma pair0_herm_im {f g : Site n → Mat} (hf : ∀ x, (f x)ᴴ = f x) (hg : ∀ x, (g x)ᴴ = g x) :
    (pair0 1 f g).im = 0 := by
  unfold pair0
  simp only [one_pow, one_mul, Complex.im_sum]
  exact Finset.sum_eq_zero fun x _ => ntr_herm_im (hf x) (hg x)

lemma pair2_herm_im {F F' : Form2 N n} (hF : ∀ μ ν x, (F μ ν x)ᴴ = F μ ν x)
    (hF' : ∀ μ ν x, (F' μ ν x)ᴴ = F' μ ν x) : (pair2 1 F F').im = 0 := by
  unfold pair2
  simp only [Complex.im_sum]
  refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
  split_ifs
  · exact pair0_herm_im (hF μ ν) (hF' μ ν)
  · rfl

section PopReal

variable (S : SeqDom)

set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S

lemma QpL_cstar (W : Site NF → Site NF → GLN) (hW : ∀ y x, (W y x : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (μ : Site NF → Mat) : QpL S W (cstar μ) = cstar (QpL S W μ) :=
  (QpStar_cstar S W hW μ).symm

lemma avgL_cstar (W : Site NF → Site NF → GLN) (hW : ∀ y x, (W y x : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (v : Site NF → Mat) : avgL S W (cstar v) = cstar (avgL S W v) := by
  funext y; exact avgW_cstar S.toDomSeq W hW y v

lemma That_cstar [NeZero N] (X : Fin 4 → Site NF → Mat) (W : Site NF → Site NF → GLN) (ΩD : Set (Site NF))
    (hU : ∀ μ x, ((cfgX X μ x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (hW : ∀ y x, (W y x : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (hK : IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq (cfgX X) W))) (u : L2 (BD S ΩD) (VS N 1)) :
    kerApply (kerT S (Subtype.val : BD S ΩD → Site NF) X W ΩD) (cstarL S u) =
      cstarL S (kerApply (kerT S (Subtype.val : BD S ΩD → Site NF) X W ΩD) u) := by
  rw [← That_kernel, ← That_kernel, unblk_cstar, QpL_cstar S W hW, Gp'_cstar S.toDomSeq _ _ _ hU hW hK,
    Gp'_cstar S.toDomSeq _ _ _ hU hW hK, avgL_cstar S W hW, blk_cstar]

lemma Tinv_cstar [NeZero N] (X : Fin 4 → Site NF → Mat) (W : Site NF → Site NF → GLN) (ΩD : Set (Site NF))
    (hU : ∀ μ x, ((cfgX X μ x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (hW : ∀ y x, (W y x : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (hK : IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq (cfgX X) W)))
    (hb : Function.Bijective (kerLin (kerT S (Subtype.val : BD S ΩD → Site NF) X W ΩD)))
    (u : L2 (BD S ΩD) (VS N 1)) : Tinv S X W ΩD (cstarL S u) = cstarL S (Tinv S X W ΩD u) := by
  apply hb.1
  show kerApply _ _ = kerApply _ _
  rw [kerApply_Tinv S _ _ ΩD hb, That_cstar S X W ΩD hU hW hK, kerApply_Tinv S _ _ ΩD hb]

/-- **`P` commutes with `f ↦ f^*`** for unitary links and transports. -/
theorem Pop_cstar [NeZero N] (X : Fin 4 → Site NF → Mat) (W : Site NF → Site NF → GLN) (ΩD : Set (Site NF))
    (hU : ∀ μ x, ((cfgX X μ x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (hW : ∀ y x, (W y x : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (hK : IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq (cfgX X) W)))
    (hb : Function.Bijective (kerLin (kerT S (Subtype.val : BD S ΩD → Site NF) X W ΩD)))
    (f : Site NF → Mat) : Pop S X W ΩD (cstar f) = cstar (Pop S X W ΩD f) := by
  show Gp' S.toDomSeq (cfgX X) W ΩD (QpL S W (unblkL S ΩD (Tinv S X W ΩD
    (blkL S ΩD (avgL S W (Gp' S.toDomSeq (cfgX X) W ΩD (cstar f))))))) = _
  rw [Gp'_cstar S.toDomSeq _ _ _ hU hW hK, avgL_cstar S W hW, blk_cstar, Tinv_cstar S X W ΩD hU hW hK hb,
    unblk_cstar, QpL_cstar S W hW, Gp'_cstar S.toDomSeq _ _ _ hU hW hK]
  rfl

end PopReal

section TUReal

variable (S : SeqDom)

set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S

lemma pair1_comm' (a : ℂ) (A B : Form1 N n) : pair1 a A B = pair1 a B A := by
  unfold pair1 pair0
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => ?_
  rw [ntr_mul_comm]

lemma pair1V_eq_pair1 [NeZero N] {J : Fin 4 → Site NF → Mat} (hJ : ∀ μ x, (J μ x)ᴴ = J μ x)
    (Y : Fin 4 → Site NF → Mat) : pair1V S J Y = (N : ℂ) * pair1 1 J Y := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  unfold pair1V pair1 pair0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [inner_emb, hJ, one_pow, one_mul]
  unfold ntr
  field_simp

lemma pairForm1_eq_pair1 (a : ℂ) (A B : Fin 4 → Site NF → Mat) : pairForm1 a A B = a ^ 4 * pair1 1 A B := by
  simp only [pairForm1, LinearMap.BilinForm.sum_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply, wpair_apply,
    pair1, pair0, one_pow, one_mul, Finset.mul_sum]

/-- **`⟨J, T(𝐔)J⟩` is real** for a hermitian `J` with values in `𝔤^c`, at unitary links and transports, when the
averages `(QJ)(c)` are hermitian. -/
theorem TU_pair_im [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Mat)
    (W : Site NF → Site NF → GLN) (hU : (cfgX X).IsGaugeField)
    (hW : ∀ y x, (W y x : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (hK : IsUnit (ckern (piD Set.univ) (DeltaS S.toDomSeq (cfgX X) W)))
    (hb : Function.Bijective (kerLin (kerT S (Subtype.val : BD S Set.univ → Site NF) X W Set.univ)))
    (J : Fin 4 → Site NF → Mat) (hJ : ∀ μ x, (J μ x)ᴴ = J μ x) (hJc : ∀ μ x, J μ x ∈ G.lieC)
    (hQ : ∀ c, (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) J c)ᴴ =
      SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) J c) :
    (pair1 1 J (TU S hG X W (QOpc S X) J)).im = 0 := by
  set U := cfgX X
  have hstar : ∀ f : Site NF → Mat, (∀ x, (f x)ᴴ = f x) → cstar f = f := fun f hf => funext hf
  -- the three terms
  have e : TU S hG X W (QOpc S X) J = hessOp a1 hG U J +
      D0 a1 U (Ds1 a1 U J - Pop S X W Set.univ (Ds1 a1 U J)) + QOpc S X J := rfl
  rw [e, pair1_add_right, pair1_add_right, Complex.add_im, Complex.add_im]
  have h1 : (pair1 1 J (hessOp a1 hG U J)).im = 0 := by
    have h := pair1_hessOp_eq a1 hG (by simp [a1]) U J hJc
    change pair1 1 J (hessOp a1 hG U J) = pair2 1 (D1 1 U J) (D1 1 U J) + hessBil 1 J J U at h
    rw [h, hessBil_self, Complex.add_im, pair2_herm_im (D1_herm hU hJ) (D1_herm hU hJ), hessForm_im hU hJ, add_zero]
  have hf : ∀ x, (Ds1 1 U J x)ᴴ = Ds1 1 U J x := Ds1_herm hU hJ
  have hPf : ∀ x, (Pop S X W Set.univ (Ds1 1 U J) x)ᴴ = Pop S X W Set.univ (Ds1 1 U J) x := fun x => by
    have := Pop_cstar S X W Set.univ hU hW hK hb (Ds1 1 U J)
    rw [hstar _ hf] at this
    exact (congrFun this x).symm
  have h2 : (pair1 1 J (D0 a1 U (Ds1 a1 U J - Pop S X W Set.univ (Ds1 a1 U J)))).im = 0 := by
    change (pair1 1 J (D0 1 U (Ds1 1 U J - Pop S X W Set.univ (Ds1 1 U J)))).im = 0
    rw [pair1_comm', pair1_D0]
    exact pair0_herm_im (fun x => by rw [Pi.sub_apply, conjTranspose_sub, hf, hPf]) hf
  have h3 : (pair1 1 J (QOpc S X J)).im = 0 := by
    have ha0 := SequenceAverages.a0_pos S
    set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
    have ha : a ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
    have eQ : QOpc S X J = (a ^ 2 * (((1 : ℝ) : ℂ))⁻¹) •
        SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U ((1 : ℝ) : ℂ) J := rfl
    rw [eQ, pair1_smul_right]
    have hP : pair1 1 J (SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U ((1 : ℝ) : ℂ) J) =
        (a ^ 4)⁻¹ * pairForm1 a (SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U
          ((1 : ℝ) : ℂ) J) J := by
      rw [pairForm1_eq_pair1, pair1_comm' 1 _ J, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 ha), one_mul]
    rw [hP, SequenceAverages.constraintOp_form]
    have hs : (∑ c : SequenceIndex.LBond S, ((c.ac : ℝ) : ℂ) ^ 2 *
        ntr (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U J c *
          SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U J c)).im = 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [Complex.mul_im, ntr_herm_im (hQ c) (hQ c)]
      have : (((c.ac : ℝ) : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
      rw [this]; ring
    rw [show a ^ 2 * (((1 : ℝ) : ℂ))⁻¹ = ((SequenceAverages.a0 S ^ 2 : ℝ) : ℂ) by
        simp only [a, Complex.ofReal_one, inv_one, mul_one]; push_cast; ring,
      show (a ^ 4)⁻¹ = (((SequenceAverages.a0 S ^ 4)⁻¹ : ℝ) : ℂ) by simp only [a]; push_cast; ring,
      Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_one, one_mul, hs, mul_zero, mul_zero]
  rw [h1, h2, h3]; ring

end TUReal

section TUPos

variable (S : SeqDom)

set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

open PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(i), `T(𝐔)` is symmetric and positive definite on the forms with values in `𝔤`, for a real
small field on the torus**: with the hypotheses of `Gs_bounds_torus` and `X` with values in `𝔤`, `⟨J, T(𝐔)J⟩` is real
(`TU_pair_im`: the reality of the Hessian form, of `P`, and of the averages, `Qseq_mem_lie_torus`) and positive for
`J ≠ 0` (`conj_U` at `φ = 0`, with the comparison of the constraint terms of `constraintOp_hQ`). -/
theorem TU_pos_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM2' : 2 * (S.L : ℝ) ≤ RMS) (hRM18 : 18 * (S.L : ℝ) ≤ RMS) (hRM11 : 11 * (S.L : ℝ) ≤ RMS)
        (hR1' : 1 ≤ S.R * S.L ^ S.mM)
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        (hGG : G.carrier ≤ G.complexified)
        {X : Fin 4 → Site NF → Mat} {α₁ η δ0 δ₁ : ℝ}
        (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ0)
        (hsmallTb : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
        (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c) (hKαc : Ko * (α₁ * S.L) ≤ c)
        (hKαc' : Ko' * (α₁ * S.L) ≤ c) (hε' : Real.exp (4 * (S.L : ℝ) ^ 3 * C' * (Ko' * (α₁ * S.L))) - 1 ≤ 1)
        (hα512 : α₁ ≤ 1 / 512) (hω : 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1) (hαZ : 324 * CZ N * (S.L : ℝ) ^ 6 * α₁ ≤ 1)
        (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ0) ≤ RMS) (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ0) ≤ RMS)
        (hsmallT : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hsmallT0 : CTd S N δ0 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hRMθs : 32 * Real.log S.L / (thetaB S N δ0 / 2) ≤ RMS)
        (hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0) ≤ RMS)
        (hRMc : (S.toContSeq).r1 (1 / 2) (3 / 4 * δ0) ≤ RMS)
        (hRMa : (S.toContSeq).r1 (1 / 2) (1 / 8 * δ0) ≤ RMS)
        (hRMq : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0) ≤ RMS)
        (hRMq2 : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0 / 2) ≤ RMS)
        (hRMs8 : 32 * Real.log S.L / (thetaB S N δ0 / 4 / 2) ≤ RMS)
        (hRMc8 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4)) ≤ RMS)
        (hRMd2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4) / 2) ≤ RMS)
        (hRMds : 32 * Real.log S.L / (2 * (7 / 16 * (thetaB S N δ0 / 4))) ≤ RMS)
        (hRMp2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMps : 32 * Real.log S.L / (2 * (7 / 16 * thetaB S N δ0)) ≤ RMS)
        (hRMsum : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0) ≤ RMS)
        (hRMsum2 : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMss : 32 * Real.log S.L / (2 * (7 / 32 * thetaB S N δ0)) ≤ RMS)
        (hR1 : 1 ≤ S.R) (hRM2 : 2 * (S.L : ℝ) ≤ RMS) (hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM)
        (hcutS : 8 * Real.exp (-(2 * (kap0 S N δ0 * (((S.L ^ S.mM : ℕ) : ℝ) / S.L)))) *
          Kbar S.L (kap0 S N δ0) (CIone S N δ0 (kap0 S N δ0)) Cbump ≤ 1 / 16)
        {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) (hΘ : ThetaIMS S N δ0 (Cloc S.L) ε ≤ 1 / 2)
        (hδ₁0 : 0 < δ₁) (hδ₁L : δ₁ ≤ 1 / (128 * S.L)) (hδ₁θ : δ₁ ≤ 1 / 4 * (7 / 32 * thetaB S N δ0))
        (hRMs₁ : 32 * Real.log S.L / δ₁ ≤ RMS) (hRM1₁ : (S.toContSeq).r1 (1 / 2) δ₁ ≤ RMS)
        (hRMF : Real.log S.L / RMS ≤ 7 / 64 * thetaB S N δ0)
        (hc : 0 < cDec S N δ0 α₁ η C Ko δ₁)
        (hc0 : 0 < (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η 0 (epsQ S N C Ko α₁ δ₁)),
      IsUnit (ckern (piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X))) ∧
      ((∀ μ x, X μ x ∈ G.lie) → ∀ J : Fin 4 → Site NF → Mat, (∀ μ x, J μ x ∈ G.lie) → J ≠ 0 →
        (pair1V S J (TU S hG X (Wf S (cfgX X)) (QOpc S X) J)).im = 0 ∧ 0 < (pair1V S J (TU S hG X (Wf S (cfgX X)) (QOpc S X) J)).re) := by
  obtain ⟨c2, Ko, C, hc2, hKo, hC, hQ⟩ := constraintOp_hQ h₀ hh₀ G hGc hN
  obtain ⟨cW, hcW, hWu⟩ := Wf_unitary h₀ hh₀ G hGc hN
  obtain ⟨cQ, hcQ, hQr⟩ := Qseq_mem_lie_torus h₀ hh₀ G hGc hN hG
  refine ⟨min c2 (min cW cQ), Ko, C, 0, 0, lt_min hc2 (lt_min hcW hcQ), hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ H hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  unfold cDec at hc
  unfold epsQ at hc hc0
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hδL : 16 * S.L * δ₁ ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * S.L)).1 hδ₁L
    have e : 16 * S.L * δ₁ = (δ₁ * (128 * S.L)) / 8 := by ring
    rw [e]; linarith
  have hθ := H.thetaB_pos (N := N)
  -- the coercivity at `φ = 0`
  obtain ⟨hQ1, hQ2⟩ := hQ S rfl hRM18 hR1' hn H.hX H.hα0 (hαc.le.trans (min_le_left _ _))
    (hKαc.trans (min_le_left _ _)) hδ₁0.le hδL (fun _ => 0)
    (fun x x' => by simp only [sub_self, abs_zero]; exact mul_nonneg hδ₁0.le (S.dF_nonneg _ _))
    (aa := ((1 : ℝ) : ℂ)) (by simp)
  refine ⟨(H.decay_U_comp hG hα512 hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8
      hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0.le hδ₁θ hδL (fun _ => 0)
      (fun x x' => by simp only [sub_self, abs_zero]; exact mul_nonneg hδ₁0.le (S.dF_nonneg _ _)) (QOpc S X) hQ1 hQ2
      hc hc0 (piF1 hG Set.univ) (fun A => piF1_idem hG _ A) (piF1_expA S hG) (piF1_pair1V S hG) 0 0).1, ?_⟩
  intro hXr J hJ hJ0
  have hco := H.conj_U hG hα512 hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8
    hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ le_rfl (by positivity) (by simp)
    (fun _ => 0) (fun _ _ => by simp) (fun B C => pair1V S B (QOpc S X C)) J
    (by simp only [neg_zero, expA_zero]; exact hQ2 J)
  simp only [neg_zero, expA_zero] at hco
  rw [← pair_TU] at hco
  have hw : 0 < wnorm S J := by
    rcases (wnorm_nonneg' S J).lt_or_eq with h | h
    · exact h
    · exact absurd (eq_zero_of_wnorm S J h.symm) hJ0
  have hg := gradNorm_nonneg' S J
  -- the reality
  have hJh : ∀ μ x, (J μ x)ᴴ = J μ x := fun μ x => (hJ μ x).1
  have hU : (cfgX X).IsGaugeField := fun μ x => G.unitary _ (RelativeAverage.exp_mem_of_lie G (hXr μ x))
  have hW := hWu S rfl hRM2' hn H.hX H.hα0 hXr (lt_of_lt_of_le hαc ((min_le_right _ _).trans (min_le_left _ _)))
  have hb := (H.block_inverse hRMb hRMs4 hsmallTb).1
  have hQh : ∀ cb, (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) J cb)ᴴ =
      SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) J cb := fun cb =>
    (hQr S rfl hRM2' hn H.hX H.hα0 hXr (lt_of_lt_of_le hαc ((min_le_right _ _).trans (min_le_right _ _))) J hJ cb).1
  have him := TU_pair_im S hG X (Wf S (cfgX X)) hU hW (H.hK (N := N)) hb J hJh
    (fun μ x => AverageHolo.lie_subset_lieC' (hJ μ x)) hQh
  rw [pair1V_eq_pair1 S hJh]
  refine ⟨by rw [Complex.mul_im, him, Complex.natCast_im]; ring, ?_⟩
  rw [← pair1V_eq_pair1 S hJh]
  have hc0' := hc0
  nlinarith

end TUPos

end SFBounds
end CoreLean

end
