module

public import CoreLean.WilsonLoop.Core.TailData
public import CoreLean.ComponentWeight
public import CoreLean.BlockWalksI

@[expose] public section

/-!
# Quadratic forms of families of walk terms

The analytic part of Core `lem:component-weight`(i), (iii), for a family of walk terms on the data of the layers.

* `norm_pairing_le_of_terms`: Schur's test: if the terms `g_ι(c)` are at most `ε b_ι Σ_{c'} e^{-θ d_{ω(ι)}(c, c')}‖f c'‖`, then the pairing of `f` with
  their sum is at most `C ε Σ_c ‖f c‖²`.
* `IsWalkFamily.norm_apply_le`: the terms of a family have this bound.
* `IsWalkFamily.norm_move_sub_le`: the change of a term along a holomorphic move of the quadruple, by the formula of Cauchy.
* `IsWalkFamily.norm_gauge_sub_le`: the change of a term under a gauge transformation close to the identity.
* `WalkMove`: the chains of such moves and transformations, with their cost; `IsWalkFamily.norm_walkMove_sub_le`: a term changes at most by the cost
  times its bound.
* `IsWalkFamily.norm_conj_sub_le`: the conjugation of a term by a matrix-valued function close to the identity (`eq:conjugate-kernel`).
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B δ : ℝ}
  {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The size of a term of the walk `ω(ι)` at a bond, for the weight `b_ι` and the decay `θ`. -/
def termSize (ω : I → RWalk hD RW) (b : I → ℝ) (θ : ℝ) (f : LBond S → Mat) (ι : I) (c : LBond S) : ℝ :=
  if cm c ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4) then b ι * ∑ c', Real.exp (-(θ * (ω ι).dist (cm c) (cm c'))) * ‖f c'‖ else 0

omit [NeZero N] in
theorem termSize_nonneg (hb : ∀ ι, 0 ≤ b ι) {θ : ℝ} {f : LBond S → Mat} (ι : I) (c : LBond S) : 0 ≤ termSize ω b θ f ι c := by
  unfold termSize
  split_ifs
  exacts [mul_nonneg (hb ι) (sum_nonneg fun c' _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)), le_rfl]

/-- A longer walk gives a small factor. -/
theorem termSize_le_of_long (hb : ∀ ι, 0 ≤ b ι) {θ θ' ℓ : ℝ} (hθ : 0 ≤ θ') {f : LBond S → Mat} {ι : I} (hℓ : ∀ y y', ℓ ≤ (ω ι).dist y y') (c : LBond S) :
    termSize ω b (θ' + θ) f ι c ≤ Real.exp (-(θ' * ℓ)) * termSize ω b θ f ι c := by
  unfold termSize
  split_ifs
  · rw [mul_left_comm, mul_sum (s := univ) (a := Real.exp _)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun c' _ => ?_) (hb ι)
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have := mul_le_mul_of_nonneg_left (hℓ (cm c) (cm c')) hθ
    linarith only [this]
  · rw [mul_zero]

/-- **The sum of the terms at a bond**: a convergent series of terms of the size `ε·termSize` has a sum with the kernel `ε N_𝒟 B e^{-θ d(c, c')}`. -/
theorem IsWalkFamily.norm_tsum_le_kernel (h : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 ≤ ε) {f : LBond S → Mat} {g : I → Mat} {s : Mat} (c : LBond S)
    (hg : HasSum g s) (hgb : ∀ ι, ‖g ι‖ ≤ ε * termSize ω b θ f ι c) :
    ‖s‖ ≤ ∑ c', ε * (countND RW * B) * Real.exp (-(θ * S.dF (cm c) (cm c'))) * ‖f c'‖ := by
  set R := ∑ c', Real.exp (-(θ * S.dF (cm c) (cm c'))) * ‖f c'‖
  have hR0 : 0 ≤ R := sum_nonneg fun c' _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  obtain ⟨hs, hle⟩ := h.tsum_bound_le hsep (cm c)
  have h1 : ∀ ι, ‖g ι‖ ≤ ε * R * (if cm c ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4) then b ι else 0) := fun ι => by
    refine (hgb ι).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε
    unfold termSize
    split_ifs
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (sum_le_sum fun c' _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)) (h.b_nonneg ι)
      exact neg_le_neg (mul_le_mul_of_nonneg_left (dF_le_dist (ω ι) _ _) hθ)
    · rw [mul_zero]
  have h2 := hg.norm_le_of_bounded (hs.hasSum.mul_left (ε * R)) h1
  refine h2.trans ((mul_le_mul_of_nonneg_left hle (mul_nonneg hε hR0)).trans (le_of_eq ?_))
  rw [mul_right_comm, mul_sum]
  exact sum_congr rfl fun c' _ => by ring

/-- The sum of the decaying kernel over the bonds. -/
theorem sum_exp_bonds_le (hRM : S.L ≤ S.R * S.L ^ S.mM) {θ : ℝ} (hθ : 0 < θ) (hr1 : (S.toContSeq).r1 (1 / 2) θ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (c : LBond S) : ∑ c' : LBond S, Real.exp (-(θ * S.dF (cm c) (cm c'))) ≤ 8 * (S.toContSeq).c1 (1 / 2) θ := by
  have h1 := RetainedVariational.retained_background_bond_summation S hθ hRM hr1 univ (layerInitialCenter c)
  refine le_trans (le_of_eq (sum_congr rfl fun c' _ => ?_)) (h1.trans (mul_le_of_le_one_right ?_ (Real.exp_le_one_iff.2 ?_)))
  · rw [layerInitialCenter_val S hRM c, neg_mul]
  · exact mul_nonneg (by norm_num) (c1_pos S (by norm_num) hθ).le
  · rw [neg_mul]
    exact neg_nonpos.2 (mul_nonneg (by linarith only [hθ]) (Real.sInf_nonneg (by rintro _ ⟨c, -, rfl⟩; exact S.dF_nonneg _ _)))

/-- **The sum of the terms of a part of the index set** at a bond, for data bounded by `t`. -/
theorem IsWalkFamily.norm_tsum_subtype_le (h : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {θ ε t : ℝ} (hθ : 0 < θ) (hr1 : (S.toContSeq).r1 (1 / 2) θ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hε : 0 ≤ ε)
    (P : I → Prop) {f : LBond S → Mat} (hf : ∀ c, ‖f c‖ ≤ t) {g : {ι // P ι} → Mat} (c : LBond S) (hg : Summable g)
    (hgb : ∀ ι, ‖g ι‖ ≤ ε * termSize ω b θ f ι.1 c) :
    ‖∑' ι, g ι‖ ≤ ε * (countND RW * B) * (8 * (S.toContSeq).c1 (1 / 2) θ) * t := by
  have hND : 0 ≤ countND RW := by unfold countND; positivity
  have hC : 0 ≤ ε * (countND RW * B) := mul_nonneg hε (mul_nonneg hND (majorant_nonneg h))
  have ht0 : 0 ≤ t := (norm_nonneg _).trans (hf c)
  refine ((h.subtypeP P).norm_tsum_le_kernel hsep hθ.le hε c hg.hasSum hgb).trans ?_
  calc _ ≤ ∑ c', ε * (countND RW * B) * t * Real.exp (-(θ * S.dF (cm c) (cm c'))) :=
        sum_le_sum fun c' _ => (mul_le_mul_of_nonneg_left (hf c') (mul_nonneg hC (Real.exp_pos _).le)).trans (le_of_eq (by ring))
    _ ≤ ε * (countND RW * B) * t * (8 * (S.toContSeq).c1 (1 / 2) θ) := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_exp_bonds_le hRM hθ hr1 c) (mul_nonneg hC ht0)
    _ = _ := by ring

/-- **Schur's test** for the pairing of the data with the sum of the terms. -/
theorem IsWalkFamily.norm_pairing_le (h : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {θ ε : ℝ} (hθ : 0 < θ) (hr1 : (S.toContSeq).r1 (1 / 2) θ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hε : 0 ≤ ε)
    {f : LBond S → Mat} {g : I → LBond S → Mat} {s : LBond S → Mat} (hg : ∀ c, HasSum (fun ι => g ι c) (s c))
    (hgb : ∀ ι c, ‖g ι c‖ ≤ ε * termSize ω b θ f ι c) :
    ‖∑ c, ntr (f c * s c)‖ ≤ ε * (countND RW * B) * (8 * (S.toContSeq).c1 (1 / 2) θ) * ∑ c, ‖f c‖ ^ 2 := by
  have hB := majorant_nonneg h
  have hND : 0 ≤ countND RW := by unfold countND; positivity
  have hC : 0 ≤ ε * (countND RW * B) := mul_nonneg hε (mul_nonneg hND hB)
  have hrow : ∀ c : LBond S, ∑ c', ε * (countND RW * B) * Real.exp (-(θ * S.dF (cm c) (cm c'))) ≤
      ε * (countND RW * B) * (8 * (S.toContSeq).c1 (1 / 2) θ) := fun c => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_exp_bonds_le hRM hθ hr1 c) hC
  have h2 := ComponentWeight.schur_quadratic (fun c c' : LBond S => (((ε * (countND RW * B) * Real.exp (-(θ * S.dF (cm c) (cm c')))) * ‖f c‖ * ‖f c'‖ : ℝ) : ℂ))
    (fun c c' => ε * (countND RW * B) * Real.exp (-(θ * S.dF (cm c) (cm c')))) (fun c => ‖f c‖) (fun c c' => mul_nonneg hC (Real.exp_pos _).le)
    (fun c c' => by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (norm_nonneg _)) (norm_nonneg _))]) hrow
    fun c' => by simp only [S.dF_comm _ (cm c')]; exact hrow c'
  refine le_trans ?_ h2
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
  rw [Complex.re_sum]
  refine ((norm_ntr_le_mul _ _).trans (mul_le_mul_of_nonneg_left (h.norm_tsum_le_kernel hsep hθ.le hε c (hg c) fun ι => hgb ι c) (norm_nonneg _))).trans (le_of_eq ?_)
  rw [mul_sum]
  exact sum_congr rfl fun c' _ => by rw [Complex.ofReal_re]; ring

/-! ### The terms of a family -/

omit [NeZero N] in
theorem termSize_mono (hb : ∀ ι, 0 ≤ b ι) {θ ρ : ℝ} {f f' : LBond S → Mat} (h : ∀ c, ‖f c‖ ≤ ρ * ‖f' c‖) (ι : I) (c : LBond S) :
    termSize ω b θ f ι c ≤ ρ * termSize ω b θ f' ι c := by
  unfold termSize
  split_ifs
  · rw [mul_left_comm, mul_sum (s := univ) (a := ρ)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun c' _ => ?_) (hb ι)
    exact (mul_le_mul_of_nonneg_left (h c') (Real.exp_pos _).le).trans (le_of_eq (by ring))
  · rw [mul_zero]

/-- **The terms of a family**, at the bonds. -/
theorem IsWalkFamily.norm_apply_le (h : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) (hRM : S.L ≤ S.R * S.L ^ S.mM) (ι : I) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 (ω ι).X Φ) (f : LBond S → Mat) (c : LBond S) : ‖K ι Φ f c‖ ≤ termSize ω b δ f ι c := by
  unfold termSize
  split_ifs with hc
  · rw [apply_eq_sum_entry, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun c' _ => ?_)
    have h1 := entry_le_of_family hRM h ι Φ hΦ c c' (f c')
    rw [zpow_zero, mul_one] at h1
    exact h1.trans (le_of_eq (by ring))
  · have h1 := h.vanishes_first ι Φ hΦ f (layerInitialCenter c) (by rw [layerInitialCenter_val S hRM c]; exact hc)
    exact (le_dataKind_blk S Φ.U _ rfl).trans h1.le

/-- **The holomorphy of a term** along a family of quadruples and of data. -/
theorem IsWalkFamily.term_analyticAt {hG : G.LieInput} (h : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) (ι : I)
    {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {U : Config N (SequenceAverages.N0 S)} {w : Pr → QuadCoord hG (S := S)}
    {f : Pr → LBond S → Matrix (Fin N) (Fin N) ℂ} {l₀ : Pr} (hw : AnalyticAt ℂ w l₀) (hf : AnalyticAt ℂ f l₀)
    (hadm : ∀ᶠ l in 𝓝 l₀, Admissible hD RW 𝔔 (ω ι).X (pt hG U (w l))) (c : LBond S) : AnalyticAt ℂ (fun l => K ι (pt hG U (w l)) (f l) c) l₀ := by
  refine analyticAt_of_linear (T := fun Φ f => K ι Φ f c) (𝒜 := {Φ | Admissible hD RW 𝔔 (ω ι).X Φ}) (fun Φ _ a f f' => ?_) (fun w₀ f hΦ => ?_) hw hf hadm
  · rw [map_add, map_smul]; rfl
  · have h1 := h.holo ι U (liftQ hG w₀) (liftQ hG) (fun w => by rw [← map_add]; exact lieCQuad_liftQ hG _) hΦ
    exact analyticAt_pi_iff.1 (((ContinuousLinearMap.apply ℂ (LBond S → Mat) f).analyticAt _).comp h1) c

/-- **The change of a term along a holomorphic move** of the quadruple which is admissible on the disc of the radius `T`. -/
theorem IsWalkFamily.norm_move_sub_le {hG : G.LieInput} (h : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) (hRM : S.L ≤ S.R * S.L ^ S.mM) (ι : I)
    {U : Config N (SequenceAverages.N0 S)} {w : ℂ → QuadCoord hG (S := S)} {T : ℝ} (hT : 1 < T) (hw : ∀ t ∈ Metric.ball (0 : ℂ) T, AnalyticAt ℂ w t)
    (hadm : ∀ t ∈ Metric.ball (0 : ℂ) T, Admissible hD RW 𝔔 (ω ι).X (pt hG U (w t))) (f : LBond S → Mat) (c : LBond S) :
    ‖K ι (pt hG U (w 1)) f c - K ι (pt hG U (w 0)) f c‖ ≤ 2 / T * termSize ω b δ f ι c := by
  refine ComponentWeight.cauchy_difference (f := fun t => K ι (pt hG U (w t)) f c) hT (fun t ht => ?_) fun t ht => h.norm_apply_le hRM ι (hadm t ht) f c
  exact (h.term_analyticAt ι (hw t ht) analyticAt_const ((Metric.isOpen_ball.eventually_mem ht).mono hadm) c).differentiableWithinAt

/-- **The change of a term under a gauge transformation** with values in `G` which is `ρ`-close to the identity on the set of the walk. -/
theorem IsWalkFamily.norm_gauge_sub_le (h : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hcx : G.carrier ≤ G.complexified) (ι : I) {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (ω ι).X Φ)
    {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier) (hΦu : Admissible hD RW 𝔔 (ω ι).X (Φ.gauge u)) {ρ : ℝ}
    (hρ : ∀ x ∈ (ω ι).X, ‖((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ ρ) (f : LBond S → Mat) (c : LBond S) :
    ‖K ι (Φ.gauge u) f c - K ι Φ f c‖ ≤ 4 * ρ * termSize ω b δ f ι c := by
  by_cases hc : cm c ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4)
  swap
  · have h0 : ∀ Ψ, Admissible hD RW 𝔔 (ω ι).X Ψ → K ι Ψ f c = 0 := fun Ψ hΨ =>
      norm_le_zero_iff.1 ((h.norm_apply_le hRM ι hΨ f c).trans (by unfold termSize; rw [ite_eq_right hc]))
    rw [h0 _ hΦu, h0 _ hΦ, sub_zero, norm_zero]
    unfold termSize
    rw [ite_eq_right hc, mul_zero]
  have hcX : cm c ∈ (ω ι).X := enl4_sub_X _ (ω ι).first_mem hc
  have hAd : ∀ {x}, x ∈ (ω ι).X → ∀ X : Mat, ‖Ad (u x) X - X‖ ≤ 2 * ρ * ‖X‖ := fun {x} hx X => by
    refine (norm_Ad_sub_le _ _).trans ?_
    have h1 : ‖((((u x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Mat)‖ ≤ 1 := (CStarRing.norm_of_mem_unitary (G.unitary _ (G.carrier.inv_mem (hu x)))).le
    exact (mul_le_of_le_one_right (by positivity) h1).trans (by
      have := mul_le_mul_of_nonneg_right (hρ x hx) (norm_nonneg X)
      linarith only [this])
  set F₀ : LBond S → Mat := (dataKind S).rest (enl (ω ι).last.1 ((ω ι).last.2 + 4)) f with hF₀
  set F₁ : LBond S → Mat := fun c' => Ad (u (cm c'))⁻¹ (F₀ c') with hF₁
  have e1 : K ι (Φ.gauge u) f c = Ad (u (cm c)) (K ι Φ F₁ c) := by
    have h1 := congrFun (h.covariant ι Φ u (fun x => hcx (hu x)) hΦ hΦu F₁) c
    have h2 : (dataKind S).act u F₁ = F₀ := funext fun c' => Ad_Ad_inv' _ _
    rw [h.reads_last ι _ hΦu f, ← hF₀, ← h2]
    exact h1
  have e2 : K ι Φ f = K ι Φ F₀ := h.reads_last ι Φ hΦ f
  have h3 : ∀ c', ‖F₀ c'‖ ≤ 1 * ‖f c'‖ := fun c' => by
    show ‖if _ then f c' else 0‖ ≤ _
    split_ifs
    · rw [one_mul]
    · rw [norm_zero]; positivity
  have h4 : ∀ c', ‖F₁ c'‖ ≤ 1 * ‖f c'‖ := fun c' => (G.opNorm_Ad (G.carrier.inv_mem (hu _)) _).le.trans (h3 c')
  have h5 : ∀ c', ‖(F₁ - F₀) c'‖ ≤ 2 * ρ * ‖f c'‖ := fun c' => by
    by_cases hx : cm c' ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)
    · have h6 : (F₁ - F₀) c' = -(Ad (u (cm c')) (F₁ c') - F₁ c') := by
        show F₁ c' - F₀ c' = -(Ad (u (cm c')) (Ad (u (cm c'))⁻¹ (F₀ c')) - F₁ c')
        rw [Ad_Ad_inv', neg_sub]
      rw [h6, norm_neg]
      refine (hAd (enl4_sub_X _ (ω ι).last_mem hx) _).trans (mul_le_mul_of_nonneg_left ((h4 c').trans (one_mul _).le) ?_)
      have := (norm_nonneg _).trans (hρ _ hcX)
      linarith only [this]
    · have h7 : F₀ c' = 0 := ite_eq_right hx
      show ‖Ad (u (cm c'))⁻¹ (F₀ c') - F₀ c'‖ ≤ _
      rw [h7, show Ad (u (cm c'))⁻¹ (0 : Mat) = 0 by simp only [Ad, mul_zero, zero_mul], sub_zero, norm_zero]
      have := (norm_nonneg _).trans (hρ _ hcX)
      positivity
  have hρ0 := (norm_nonneg _).trans (hρ _ hcX)
  have e3 : K ι (Φ.gauge u) f c - K ι Φ f c = (Ad (u (cm c)) (K ι Φ F₁ c) - K ι Φ F₁ c) + K ι Φ (F₁ - F₀) c := by
    rw [e1, e2, map_sub, Pi.sub_apply]
    abel
  have h8 := (h.norm_apply_le hRM ι hΦ F₁ c).trans (termSize_mono h.b_nonneg h4 ι c)
  have h9 := (h.norm_apply_le hRM ι hΦ (F₁ - F₀) c).trans (termSize_mono h.b_nonneg h5 ι c)
  rw [e3]
  refine (norm_add_le _ _).trans ((add_le_add ((hAd hcX _).trans (mul_le_mul_of_nonneg_left h8 (by positivity))) h9).trans (le_of_eq ?_))
  ring

/-! ### Chains of moves -/

/-- **A chain of moves** of quadruples on a set `X`, with its cost: a holomorphic move which is admissible on the disc of the radius `T` costs `2/T`, a
gauge transformation with values in `G` which is `ρ`-close to the identity on `X` costs `4ρ`, and a chain can be reversed and continued. -/
inductive WalkMove (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (hG : G.LieInput) (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))
    (X : Set (Site (SequenceAverages.N0 S))) : Quad S N → Quad S N → ℝ → Prop
  | move {Φ Φ' : Quad S N} (U : Config N (SequenceAverages.N0 S)) (w : ℂ → QuadCoord hG (S := S)) {T : ℝ} (hT : 1 < T)
      (hw : ∀ t ∈ Metric.ball (0 : ℂ) T, AnalyticAt ℂ w t) (hadm : ∀ t ∈ Metric.ball (0 : ℂ) T, Admissible hD RW 𝔔 X (pt hG U (w t)))
      (h0 : Φ.EqOn (pt hG U (w 0)) X) (h1 : Φ'.EqOn (pt hG U (w 1)) X) : WalkMove hD RW hG 𝔔 X Φ Φ' (2 / T)
  | gauge {Φ Φ' : Quad S N} (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) {ρ : ℝ} (hΦ : Admissible hD RW 𝔔 X Φ)
      (hu : ∀ x, u x ∈ G.carrier) (hΦu : Admissible hD RW 𝔔 X (Φ.gauge u))
      (hρ : ∀ x ∈ X, ‖((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ρ) (h1 : Φ'.EqOn (Φ.gauge u) X) :
      WalkMove hD RW hG 𝔔 X Φ Φ' (4 * ρ)
  | symm {Φ Φ' : Quad S N} {ε : ℝ} (h : WalkMove hD RW hG 𝔔 X Φ Φ' ε) : WalkMove hD RW hG 𝔔 X Φ' Φ ε
  | trans {Φ Φ' Φ'' : Quad S N} {ε ε' : ℝ} (h : WalkMove hD RW hG 𝔔 X Φ Φ' ε) (h' : WalkMove hD RW hG 𝔔 X Φ' Φ'' ε') :
      WalkMove hD RW hG 𝔔 X Φ Φ'' (ε + ε')

/-- **The change of a term along a chain of moves** is at most the cost of the chain times the bound of the term. -/
theorem IsWalkFamily.norm_walkMove_sub_le {hG : G.LieInput} (h : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (hcx : G.carrier ≤ G.complexified) (ι : I) {Φ Φ' : Quad S N} {ε : ℝ}
    (hm : WalkMove hD RW hG 𝔔 (ω ι).X Φ Φ' ε) (f : LBond S → Mat) (c : LBond S) :
    ‖K ι Φ' f c - K ι Φ f c‖ ≤ ε * termSize ω b δ f ι c := by
  induction hm with
  | move U w hT hw hadm h0 h1 =>
    rw [h.local_quad ι _ _ h0, h.local_quad ι _ _ h1]
    exact h.norm_move_sub_le hRM ι hT hw hadm f c
  | gauge u hΦ hu hΦu hρ h1 =>
    rw [h.local_quad ι _ _ h1]
    exact h.norm_gauge_sub_le hRM hcx ι hΦ hu hΦu hρ f c
  | symm _ ih => rw [norm_sub_rev]; exact ih
  | trans _ _ ih ih' =>
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add ih' ih).trans (le_of_eq (by ring)))

/-- **The conjugation of a term** (Core, `eq:conjugate-kernel`) by a matrix-valued function whose adjoint actions on the set of the walk are `η`-close to
the identity. -/
theorem IsWalkFamily.norm_conj_sub_le (h : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K) (hRM : S.L ≤ S.R * S.L ^ S.mM) (ι : I)
    {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (ω ι).X Φ) {g : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hg : ∀ x ∈ (ω ι).X, ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (g x) Z - Z‖ ≤ η * ‖Z‖ ∧ ‖Ad (g x)⁻¹ Z - Z‖ ≤ η * ‖Z‖)
    (f : LBond S → Mat) (c : LBond S) :
    ‖Ad (g (cm c)) (K ι Φ (fun c' => Ad (g (cm c'))⁻¹ (f c')) c) - K ι Φ f c‖ ≤ 3 * η * termSize ω b δ f ι c := by
  have h0 : 0 ≤ termSize ω b δ f ι c := termSize_nonneg h.b_nonneg ι c
  by_cases hc : cm c ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4)
  swap
  · have h1 : ∀ f', K ι Φ f' c = 0 := fun f' =>
      norm_le_zero_iff.1 ((h.norm_apply_le hRM ι hΦ f' c).trans (by unfold termSize; rw [ite_eq_right hc]))
    rw [h1, h1, show Ad (g (cm c)) (0 : Mat) = 0 by simp only [Ad, mul_zero, zero_mul], sub_zero, norm_zero]
    positivity
  have hcX : cm c ∈ (ω ι).X := enl4_sub_X _ (ω ι).first_mem hc
  set r := (dataKind (N := N) S).rest (enl (ω ι).last.1 ((ω ι).last.2 + 4))
  set f₁ : LBond S → Mat := fun c' => Ad (g (cm c'))⁻¹ (f c')
  have h2 : ∀ c', ‖(r f₁ - r f) c'‖ ≤ η * ‖f c'‖ := fun c' => by
    show ‖(if _ then f₁ c' else 0) - (if _ then f c' else 0)‖ ≤ _
    split_ifs with hx
    · exact (hg _ (enl4_sub_X _ (ω ι).last_mem hx) _).2
    · rw [sub_zero, norm_zero]; positivity
  have h3 : ‖K ι Φ f₁ c - K ι Φ f c‖ ≤ η * termSize ω b δ f ι c := by
    rw [h.reads_last ι Φ hΦ f₁, h.reads_last ι Φ hΦ f, ← Pi.sub_apply, ← map_sub]
    exact (h.norm_apply_le hRM ι hΦ _ c).trans (termSize_mono h.b_nonneg h2 ι c)
  have h4 := h.norm_apply_le hRM ι hΦ f c
  have h5 : ‖K ι Φ f₁ c‖ ≤ 2 * termSize ω b δ f ι c := by
    have h6 := norm_add_le (K ι Φ f₁ c - K ι Φ f c) (K ι Φ f c)
    rw [sub_add_cancel] at h6
    have h7 := mul_le_of_le_one_left h0 hη1
    linarith only [h6, h7, h3, h4]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (K ι Φ f₁ c) _).trans ((add_le_add (((hg _ hcX _).1).trans (mul_le_mul_of_nonneg_left h5 hη0)) h3).trans
    (le_of_eq (by ring)))

end CoreLean.WalkFamilies

end
