import CoreLean.RetainedGlobalBounds
import CoreLean.RetainedLandauDivergenceCutoff
import CoreLean.HolderTransports
import CoreLean.DeterminingBlockCutoff

/-! Global Hölder estimates for physical Dirichlet propagators. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators
  PairConcrete Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a₀ * aB S y)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "oneField[" f "]" => (fun _ : Unit => f)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

/-- The constant comparing neighbouring weighted block norms. -/
def retainedHolderNeighbourConstant (S : SeqDom) (r : ℝ) : ℝ :=
  (S.L : ℝ)^10 * Real.exp (r * (S.L : ℝ)^4)

/-- The coefficient for two physical differences of the Green response. -/
def retainedGlobalMixedHolderConstant (S : SeqDom) (r B₀ B'₀ : ℝ) : ℝ :=
  (S.L : ℝ)^4 * (2 * (2^15 * (S.L : ℝ)^2) + 2) * S.toContSeq.c1 (1 / 2) (r / 2) * B'₀ +
    2 * Real.exp r * retainedGlobalBoundConstant S r B₀

/-- The coefficient for the local Hölder norm of the scalar divergence response. -/
def retainedGlobalSourceHolderConstant (S : SeqDom) (r B₀ Bβ : ℝ) : ℝ :=
  retainedHolderNeighbourConstant S r *
    ((1 + 8 * Real.exp r) * retainedGlobalBoundConstant S r B₀ +
      2^7 * (S.L : ℝ)^6 * (2^15 * (S.L : ℝ)^2 + 1) * S.toContSeq.c1 (1 / 2) (r / 2) * Bβ)

/-- The weighted mixed differences of the scalar and vector Green operators. -/
structure RetainedGlobalMixedHolderClaims {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (r ε Bh : ℝ) : Prop where
  scalarMixed :
    ∀ (w : Bp S → ℝ), landauWeightOfRate (r / 8) w → ∀ σ : ℝ, |σ| ≤ 4 →
    ∀ f : Fin 4 → Scalars, (∀ i x, f i x ∈ G.lieC) →
      let G' := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
      RetainedWeightedValueBound w σ (D0L (a₀ : ℂ) V (G' (Ds1L (a₀ : ℂ) V f)))
        (Bh * landauLocalHolderNorm V w ε σ f)
  vectorMixed :
    ∀ (w : Bp S → ℝ), landauWeightOfRate (r / 8) w → ∀ σ : ℝ, |σ| ≤ 4 →
    ∀ f : Fin 4 → Forms,
      let Gs := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
      ∀ κ, RetainedWeightedValueBound w σ
        (vectorSignedDiff true (a₀ : ℂ) V κ (Gs (physicalVectorDivergence false (a₀ : ℂ) V f)))
        (Bh * landauLocalHolderNorm V w ε σ (fun i : Fin 4 × Fin 4 => f i.1 i.2))

/-- The global Hölder conclusions on full fine-lattice sources. -/
structure RetainedGlobalHolderClaims {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (r β ε Bh B'h : ℝ) : Prop extends RetainedGlobalMixedHolderClaims hG ΩD V r ε Bh where
  scalarSource :
    ∀ (w : Bp S → ℝ), landauWeightOfRate (r / 8) w → ∀ σ : ℝ, -4 ≤ σ → σ ≤ 3 →
    ∀ (f : Fin 4 → Scalars) (M : ℝ), 0 ≤ M → (∀ i x, f i x ∈ G.lieC) →
      RetainedWeightedValueBound w σ f M →
      let G' := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
      landauLocalHolderNorm V w β (σ + 1) oneField[G' (Ds1L (a₀ : ℂ) V f)] ≤ B'h * M
  scalarField :
    ∀ (w : Bp S → ℝ), landauWeightOfRate (r / 8) w → ∀ σ : ℝ, -4 ≤ σ → σ ≤ 3 →
    ∀ (f : Scalars) (M D : ℝ), 0 ≤ M → 0 ≤ D →
      RetainedWeightedValueBound w σ oneField[f] M →
      RetainedWeightedValueBound w (σ - 1) (D0L (a₀ : ℂ) V f) D →
      landauLocalHolderNorm V w β σ oneField[f] ≤ 2 * retainedHolderNeighbourConstant S r * (M + D)

/-- The global Hölder lemma with the physical block estimates and the
fine-model form of the manuscript regularity hypothesis. -/
def RetainedGlobalHolderTheorem : Prop :=
  ∀ {G : GaugeGroup N} (hG : G.LieInput) {ΩD : Set (Tor (ellT S.L S.mT))}
    (U : Config N (SequenceAverages.N0 S)) (X : Forms) {α r β ε B₀ Bβ B'₀ B'β : ℝ},
    (∀ μ x, (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
    32 * S.L * α ≤ 1 → RegA S.toDomSeq X α →
    PhysicalPropagatorBounds hG ΩD U (expMul 1 X U) r β ε B₀ Bβ B'₀ B'β →
    0 < r → 0 < β → β < 1 → 0 < ε → ε ≤ 1 →
    0 ≤ B₀ → 0 ≤ Bβ → 0 ≤ B'₀ →
    32 * Real.log S.L / r ≤ RM → S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM →
    (S.L : ℝ)^2 ≤ RM →
    RetainedGlobalHolderClaims hG ΩD (expMul 1 X U) r β ε
      (retainedGlobalMixedHolderConstant S r B₀ B'₀)
      (retainedGlobalSourceHolderConstant S r B₀ Bβ)

/-- The determining partition has the prescribed cutoff bound already
at the manuscript separation threshold. -/
theorem determiningCutoff_holder_of_separation (hRM : (S.L : ℝ)^2 ≤ RM)
    (y : Bp S) {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    BlockHolderCutoff S y β (determiningCutoff y) 1 (2 ^ 15 * (S.L : ℝ)^2) := by
  have hDom : ((S.toDomSeq).L : ℝ)^2 ≤ S.toDomSeq.RM := by
    simpa only [toDomSeq_L, toDomSeq_RM] using hRM
  obtain ⟨hz, hs, _, _, hm⟩ := S.toDomSeq.block_partition hDom
  rw [B_eq_detB] at hz hm
  refine ⟨?_, ?_, ?_⟩
  · exact hs y.1
  · intro x
    rw [determiningCutoff, abs_of_nonneg (hz y.1 y.2 x).1]
    exact (hz y.1 y.2 x).2
  · intro x x' hxx'
    let t := (Blocks.d1 x x' : ℝ) / aB S y
    have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le
    have ht₁ : t ≤ 1 := (div_le_one (aB_pos S y)).2 (by dsimp only [aB]; exact_mod_cast hxx')
    have hp : t ≤ t ^ β := by
      rcases hβ.eq_or_lt with he | hp
      · rwa [← he, Real.rpow_zero]
      · exact LocalLaplacian.rpow_ge_self ht ht₁ hp hβ₁
    rw [abs_sub_comm]
    calc
      _ ≤ 2 ^ 15 * (S.L : ℝ)^2 * (Blocks.d1 x x' : ℝ) / aB S y := hm y.1 y.2 x x' hxx'
      _ = 2 ^ 15 * (S.L : ℝ)^2 * t := by dsimp only [t]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

set_option maxHeartbeats 2000000 in
-- Extract the two local suprema together so the source constant is preserved.
theorem local_box_envelopes {ι : Type} [Finite ι]
    (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    (ε σ : ℝ) (f : ι → Scalars) (y : Bp S) :
    ∃ A H : ℝ, 0 ≤ A ∧ 0 ≤ H ∧
      w y * (A + H) ≤ spacing[y]^σ * landauLocalHolderNorm V w ε σ f ∧
      (∀ i x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ‖f i x‖ ≤ A) ∧
      ∀ i x x' (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 →
      x ≠ x' → Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      ‖Ad (V.hol γ) (f i x') - f i x‖ ≤ ((Blocks.d1 x x' : ℝ) / aB S y)^ε * H := by
  let j (p : Bp S) := S.toDomSeq.sc p.1
  let cube (p : Bp S) : Set Fine := {x | Blocks.dinf p.1 x < S.L ^ j p}
  let values (p : Bp S) : Set ℝ := {t | ∃ i x, x ∈ cube p ∧ t = ‖f i x‖}
  let terms (p : Bp S) : Set ℝ := {t | ∃ i x x' γ,
    x ∈ cube p ∧ x' ∈ cube p ∧ x ≠ x' ∧ Blocks.d1 x x' ≤ S.L ^ j p ∧ IsShortest x x' γ ∧
    t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j p)^(-ε) * ‖Ad (V.hol γ) (f i x') - f i x‖}
  let A (p : Bp S) := sSup (values p)
  let H (p : Bp S) := sSup (terms p)
  have hA : 0 ≤ A y := by
    refine Real.sSup_nonneg ?_
    rintro t ⟨_, _, _, rfl⟩
    exact norm_nonneg _
  have hH : 0 ≤ H y := by
    refine Real.sSup_nonneg ?_
    rintro t ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    positivity
  have hAe : BddAbove (values y) := by
    refine ((Set.finite_range (fun q : ι × Fine => ‖f q.1 q.2‖)).subset ?_).bddAbove
    rintro t ⟨i, x, _, rfl⟩
    exact ⟨(i, x), rfl⟩
  have hHe : BddAbove (terms y) := by
    apply (holderTerms_finite (L := S.L) (j := j y) (U := V) (β := ε) (f := f)).bddAbove.mono
    rintro t ⟨i, x, x', γ, _, _, hne, hd, hp, rfl⟩
    exact ⟨i, x, x', γ, hne, hd, hp, rfl⟩
  have hCube (x : Fine) (hx : Blocks.dinf x y.1 < S.L ^ j y) : x ∈ cube y := by
    change Blocks.dinf y.1 x < S.L ^ j y
    rwa [Blocks.dinf_comm]
  refine ⟨A y, H y, hA, hH, ?_, ?_, ?_⟩
  · have hs := mul_pos (a0_pos S) (aB_pos S y)
    have h := le_ciSup
      (Set.finite_range (fun p : Bp S => w p * spacing[p]^(-σ) * (A p + H p))).bddAbove y
    change w y * spacing[y]^(-σ) * (A y + H y) ≤ landauLocalHolderNorm V w ε σ f at h
    have he : spacing[y]^σ * spacing[y]^(-σ) = 1 := by
      rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
    calc
      _ = spacing[y]^σ * (w y * spacing[y]^(-σ) * (A y + H y)) := by
        rw [show spacing[y]^σ * (w y * spacing[y]^(-σ) * (A y + H y)) =
          (spacing[y]^σ * spacing[y]^(-σ)) * (w y * (A y + H y)) by ring, he, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  · intro i x hx
    exact le_csSup hAe ⟨i, x, hCube x hx, rfl⟩
  · intro i x x' γ hx hx' hne hd hp
    apply (term_le_iff hne S.Lpos _ _).mp
    exact le_csSup hHe ⟨i, x, x', γ, hCube x hx, hCube x' hx', hne, hd, hp, rfl⟩

/-- On a determining cutoff, transporting with the reference gauge
field costs at most one source supremum in the Hölder bound. -/
theorem retained_cutoff_holder_real_le_complex
    (U : Config N (SequenceAverages.N0 S)) (X : Forms) {α ε F H : ℝ}
    (hRM : 3 * (S.L : ℝ) ≤ RM)
    (hU : ∀ μ x, (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hα : 32 * S.L * α ≤ 1) (hReg : RegA S.toDomSeq X α)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (y : Bp S) (g : Scalars)
    (hSupp : ∀ x, S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → g x = 0)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hVal : ∀ x, ‖g x‖ ≤ F)
    (hLocal : holderNorm S.L (S.toDomSeq.sc y.1) (expMul 1 X U) ε oneField[g] ≤ H) :
    holderNorm S.L (S.toDomSeq.sc y.1) U ε oneField[g] ≤ H + F := by
  have h12 : 12 * S.L * α ≤ 1 := by
    have h0 := alpha_nonneg S.toDomSeq hReg
    linarith only [hα, mul_nonneg (Nat.cast_nonneg S.L) h0]
  refine (holderNorm_le_iff (add_nonneg hH hF)).2 fun i x x' γ hne hd hp => ?_
  have hnear (hh : g x' ≠ 0) : ∃ z ∈ S.toDomSeq.Ω (S.toDomSeq.sc y.1),
      Blocks.dinf x' z ≤ S.L ^ S.toDomSeq.sc y.1 :=
    ⟨y.1, S.toDomSeq.mem_sc y.1, le_of_lt (lt_of_not_ge fun hz => hh (hSupp _ hz))⟩
  have hDom : 3 * ((S.toDomSeq).L : ℝ) ≤ (S.toDomSeq).RM :=
    by simpa only [toDomSeq_L, toDomSeq_RM] using hRM
  have hDiff := holder_transports_iii S.toDomSeq hDom X U hU hα hReg hVal hε hε₁
    (S.toDomSeq.sc_le y.1) hne hp hd hnear
  have hV := (le_holderNorm i hne hd hp).trans hLocal
  have hc := mul_le_mul_of_nonneg_right h12 hF
  have hL := (abs_le.mp hDiff).1
  simp only [toDomSeq_L] at hL
  linarith only [hV, hL, hc]

private theorem sum_determining_cutoffs {ι : Type} (f : ι → Scalars) :
    (∑ p : Bp S, fun i => hmulL (determiningCutoff p) (f i)) = f := by
  classical
  funext i x
  simp only [Finset.sum_apply]
  change (∑ p : Bp S, (determiningCutoff p x : ℂ) • f i x) = f i x
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, determiningCutoff_sum, Complex.ofReal_one, one_smul]

set_option maxHeartbeats 2200000 in
-- Use common value and modulus envelopes for the tensor components.
private theorem retained_weighted_cutoff_envelopes {ι : Type} [Finite ι]
    (U : Config N (SequenceAverages.N0 S)) (X : Forms) {α ε σ : ℝ}
    (hU : ∀ i x, (U i x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hα : 32 * S.L * α ≤ 1) (hReg : RegA S.toDomSeq X α)
    (hRM : (S.L : ℝ)^2 ≤ RM) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (w : Bp S → ℝ) (hw : ∀ p, 0 < w p) (f : ι → Scalars) :
    let V := expMul 1 X U
    let C := 2 * (2^15 * (S.L : ℝ)^2) + 2
    let M := landauLocalHolderNorm V w ε σ f
    0 ≤ M ∧ ∃ A H : Bp S → ℝ,
      (∀ p, 0 ≤ A p ∧ 0 ≤ H p ∧ w p * (A p + H p) ≤ spacing[p]^σ * (C * M)) ∧
      (∀ p i x, ‖hmulL (determiningCutoff p) (f i) x‖ ≤ A p) ∧
      (∀ p i, holderNorm S.L (S.toDomSeq.sc p.1) U ε oneField[hmulL (determiningCutoff p) (f i)] ≤ H p) := by
  classical
  intro V C M
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hRM' : 3 * (S.L : ℝ) ≤ RM := by nlinarith only [hRM, hL]
  let Z := 2^15 * (S.L : ℝ)^2
  have hz : 0 ≤ Z := by positivity
  choose A H hA hH hMass hVal hMod using fun p =>
    local_box_envelopes V w hw ε σ f p
  let p₀ : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  have hM : 0 ≤ M := by
    have hSp := Real.rpow_pos_of_pos (mul_pos (a0_pos S) (aB_pos S p₀)) σ
    exact (mul_nonneg_iff_of_pos_left hSp).1
      ((mul_nonneg (hw p₀).le (add_nonneg (hA p₀) (hH p₀))).trans (hMass p₀))
  let J (p : Bp S) := H p + (2 * Z + 1) * A p
  have hCut (p : Bp S) (i : ι) :
      ‖hmulL (determiningCutoff p) (f i)‖ ≤ A p ∧
      holderNorm S.L (S.toDomSeq.sc p.1) V ε oneField[hmulL (determiningCutoff p) (f i)] ≤
        H p + 2 * Z * A p := by
    have hζ := determiningCutoff_holder_of_separation hRM p hε.le hε₁
    have hTr := vectorBlockTransports_expMul hRM' X U hU hα hReg p
    have hh := landauScalarCutoffBounds_of_local V p ε (determiningCutoff p) (f i)
      hζ (by norm_num) hz (hA p) (hH p) (by norm_num : (1 : ℝ) ≤ 2)
      (hVal p i) (hMod p i) (fun x x' γ hx' hlen hp =>
        hTr x γ (Or.inr (hp.2.1.symm ▸ hx')) hp.1 (hp.2.2.trans_le hlen) (f i x'))
    refine ⟨by simpa only [one_mul] using hh.1, hh.2.trans_eq ?_⟩
    dsimp only [Z]
    ring
  refine ⟨hM, A, J, ?_, ?_, ?_⟩
  · intro p
    have hJ : 0 ≤ J p := add_nonneg (hH p)
      (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hz) zero_le_one) (hA p))
    refine ⟨hA p, hJ, ?_⟩
    change w p * (A p + (H p + (2 * Z + 1) * A p)) ≤ spacing[p]^σ * ((2 * Z + 2) * M)
    calc
      _ ≤ w p * ((2 * Z + 2) * (A p + H p)) := by
        apply mul_le_mul_of_nonneg_left _ (hw p).le
        nlinarith only [mul_nonneg hz (hH p), hH p]
      _ = (2 * Z + 2) * (w p * (A p + H p)) := by ring
      _ ≤ _ := by
        simpa only [mul_left_comm (2 * Z + 2)] using
          mul_le_mul_of_nonneg_left (hMass p) (by positivity : 0 ≤ 2 * Z + 2)
  · intro p i x
    exact (norm_le_pi_norm _ x).trans (hCut p i).1
  · intro p i
    let g := hmulL (determiningCutoff p) (f i)
    have hSupp (x : Fine) (hx : S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf x p.1) : g x = 0 := by
      have h := (determiningCutoff_holder_of_separation hRM p hε.le hε₁).supported x hx
      change (determiningCutoff p x : ℂ) • f i x = 0
      rw [h, Complex.ofReal_zero, zero_smul]
    have h0 : 0 ≤ H p + 2 * Z * A p := add_nonneg (hH p)
      (mul_nonneg (mul_nonneg (by norm_num) hz) (hA p))
    have h := retained_cutoff_holder_real_le_complex U X hRM' hU hα hReg hε hε₁ p g hSupp
      (hA p) h0 (fun x => (norm_le_pi_norm _ x).trans (hCut p i).1) (hCut p i).2
    exact h.trans_eq (by dsimp only [J]; ring)

set_option maxHeartbeats 2400000 in
-- The same weighted shell sum applies to the scalar and vector output derivatives.
private theorem retained_second_difference_from_cutoffs {ι : Type} [Fintype ι]
    (T : (ι → Scalars) →ₗ[ℂ] Scalars) (f : ι → Scalars) (w : Bp S → ℝ)
    {r σ B M : ℝ} (hw : landauWeightOfRate (r / 8) w) (hr : 0 < r)
    (hScale : 4 * Real.log S.L ≤ r / 8 * RM)
    (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM)
    (hσ : |σ| ≤ 4) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (A H : Bp S → ℝ) (hAH : ∀ p, 0 ≤ A p ∧ 0 ≤ H p ∧ w p * (A p + H p) ≤ spacing[p]^σ * M)
    (y : Bp S) (x : Fine)
    (hRow : ∀ p : Bp S, ‖T (fun i => hmulL (determiningCutoff p) (f i)) x‖ ≤
      (B * Real.exp (-(r * dB S y p))) * (A p + H p)) :
    w y * ‖T f x‖ ≤ (S.L : ℝ)^4 * B * S.toContSeq.c1 (1 / 2) (r / 2) * spacing[y]^σ * M := by
  let Λ (p : Bp S) := A p + H p
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hVal : ‖T f x‖ ≤ ∑ p : Bp S, B * spacing[y]^(0 : ℝ) * Real.exp (-(r * dB S y p)) * Λ p := by
    conv_lhs => rw [← sum_determining_cutoffs f]
    rw [map_sum, Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    simpa only [Real.rpow_zero, mul_one, Λ] using hRow p
  have h := GlobalBounds.weighted_kernel_bound (Finset.univ : Finset (Bp S))
    (fun p => S.toDomSeq.sc p.1) (dB S) w Λ
    (δ := r) (θ := r / 8) (B₀ := B) (p := 0) hL (a0_pos S) S.RMS_pos hScale hσ hB hM
    (dB_nonneg S) (fun p p' => sc_sub_le_dF S p.1 p'.1) hw.2 (fun p => (hw.1 p).le)
    (fun p => add_nonneg (hAH p).1 (hAH p).2.1)
    (fun p _ => by simpa only [mul_comm a₀, aB] using (hAH p).2.2)
    (y := y) (retained_global_row_sum hr hSum (by linarith : r / 2 ≤ r) y)
    (by simpa only [mul_comm a₀, aB] using hVal)
  simpa only [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, add_zero, mul_comm a₀, aB] using h

private theorem global_holder_cutoff_supported {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hRM : (S.L : ℝ)^2 ≤ RM) (p : Bp S) (f : Scalars) (x : Fine)
    (hx : aB S p ≤ (Blocks.dinf x p.1 : ℝ)) :
    hmulL (determiningCutoff p) f x = 0 := by
  have h := (determiningCutoff_holder_of_separation hRM p hε hε₁).supported x
    (by dsimp only [aB] at hx; exact_mod_cast hx)
  change (determiningCutoff p x : ℂ) • f x = 0
  rw [h, Complex.ofReal_zero, zero_smul]

private theorem global_holder_mixed_interior_le {r B₀ B'₀ σ M : ℝ} (y : Bp S)
    (hB₀ : 0 ≤ B₀) (hM : 0 ≤ M) :
    (S.L : ℝ)^4 * B'₀ * S.toContSeq.c1 (1 / 2) (r / 2) * spacing[y]^σ *
      ((2 * (2^15 * (S.L : ℝ)^2) + 2) * M) ≤
      spacing[y]^σ * (retainedGlobalMixedHolderConstant S r B₀ B'₀ * M) := by
  have hPos : 0 ≤ 2 * Real.exp r * retainedGlobalBoundConstant S r B₀ := by
    dsimp only [retainedGlobalBoundConstant, Summation.ContSeq.c1]
    positivity
  unfold retainedGlobalMixedHolderConstant
  have h := mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le σ) hPos) hM
  linarith only [h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Apply the mixed vector row after localizing the source family.
/-- The weighted vector mixed difference for either source difference,
with the same coefficient as the global Hölder lemma. -/
theorem retained_global_vector_mixed_holder_bounds {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (U : Config N (SequenceAverages.N0 S)) (X : Forms) {α r β ε B₀ Bβ B'₀ B'β : ℝ}
    (hU : ∀ μ x, (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hα : 32 * S.L * α ≤ 1) (hReg : RegA S.toDomSeq X α)
    (hBounds : VectorPhysicalPropagatorClaims hG ΩD U (expMul 1 X U) r β ε B₀ Bβ B'₀ B'β)
    (hr : 0 < r) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB₀ : 0 ≤ B₀) (hB'₀ : 0 ≤ B'₀)
    (hSep : 32 * Real.log S.L / r ≤ RM) (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM)
    (hRM : (S.L : ℝ)^2 ≤ RM) (d : Bool) :
    let V := expMul 1 X U
    ∀ (w : Bp S → ℝ), landauWeightOfRate (r / 8) w → ∀ σ : ℝ, |σ| ≤ 4 →
    ∀ f : Fin 4 → Forms,
      let Gs := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
      ∀ κ, RetainedWeightedValueBound w σ
        (vectorSignedDiff true (a₀ : ℂ) V κ (Gs (physicalVectorDivergence d (a₀ : ℂ) V f)))
        (retainedGlobalMixedHolderConstant S r B₀ B'₀ *
          landauLocalHolderNorm V w ε σ (fun i : Fin 4 × Fin 4 => f i.1 i.2)) := by
  intro V w hw σ hσ f Gs κ
  have hScale : 4 * Real.log S.L ≤ r / 8 * RM := by
    have h := (div_le_iff₀ hr).1 hSep
    linarith only [h]
  let fc (i : Fin 4 × Fin 4) := f i.1 i.2
  obtain ⟨hM, A, H, hAH, hValue, hHolder⟩ :=
    retained_weighted_cutoff_envelopes U X hU hα hReg hRM hε hε₁ w hw.1 fc
  intro y i x hx
  let curryL : ((Fin 4 × Fin 4) → Scalars) →ₗ[ℂ] (Fin 4 → Forms) :=
    LinearMap.pi fun j => LinearMap.pi fun k => LinearMap.proj (j, k)
  let T : ((Fin 4 × Fin 4) → Scalars) →ₗ[ℂ] Scalars :=
    LinearMap.proj i ∘ₗ vectorSignedDiff true (a₀ : ℂ) V κ ∘ₗ Gs ∘ₗ
      physicalVectorDivergenceL d (a₀ : ℂ) V ∘ₗ curryL
  have h := retained_second_difference_from_cutoffs T fc w hw hr hScale hSum hσ hB'₀
    (by positivity) A H hAH y x ?_
  · have hCurry : curryL fc = f := by funext j k; rfl
    change w y * ‖vectorSignedDiff true (a₀ : ℂ) V κ
      (Gs (physicalVectorDivergenceL d (a₀ : ℂ) V (curryL fc))) i x‖ ≤ _ at h
    rw [hCurry, physicalVectorDivergenceL_apply] at h
    exact h.trans (global_holder_mixed_interior_le y hB₀ hM)
  intro p
  let F (j k : Fin 4) := hmulL (determiningCutoff p) (f j k)
  have hCurry : curryL (fun i => hmulL (determiningCutoff p) (fc i)) = F := by
    funext j k
    rfl
  change ‖vectorSignedDiff true (a₀ : ℂ) V κ (Gs
    (physicalVectorDivergenceL d (a₀ : ℂ) V (curryL (fun i => hmulL (determiningCutoff p) (fc i))))) i x‖ ≤ _
  rw [hCurry, physicalVectorDivergenceL_apply]
  have h := (hBounds.sourcePointwise y p x hx true d i κ F (A p) (hAH p).1
    (fun j k z => hValue p (j,k) z)).2
    (fun j k z hz => global_holder_cutoff_supported hε.le hε₁ hRM p (f j k) z hz)
    (H p) (hAH p).2.1 (fun j k => hHolder p (j,k))
  rwa [add_comm (H p)] at h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3400000 in
-- Apply the physical mixed estimate after localizing only the source.
/-- The scalar and vector mixed differences in any weight of the common
rate. The sources are arbitrary on the fine torus. -/
theorem retained_global_mixed_holder_bounds {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (U : Config N (SequenceAverages.N0 S)) (X : Forms) {α r β ε B₀ Bβ B'₀ B'β : ℝ}
    (hU : ∀ μ x, (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hα : 32 * S.L * α ≤ 1) (hReg : RegA S.toDomSeq X α)
    (hBounds : PhysicalPropagatorBounds hG ΩD U (expMul 1 X U) r β ε B₀ Bβ B'₀ B'β)
    (hr : 0 < r) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hB₀ : 0 ≤ B₀) (hB'₀ : 0 ≤ B'₀)
    (hSep : 32 * Real.log S.L / r ≤ RM) (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM)
    (hRM : (S.L : ℝ)^2 ≤ RM) :
    RetainedGlobalMixedHolderClaims hG ΩD (expMul 1 X U) r ε
      (retainedGlobalMixedHolderConstant S r B₀ B'₀) := by
  let V := expMul 1 X U
  have hScale : 4 * Real.log S.L ≤ r / 8 * RM := by
    have h := (div_le_iff₀ hr).1 hSep
    linarith only [h]
  constructor
  · intro w hw σ hσ f hf G'
    obtain ⟨hM, A, H, hAH, hValue, hHolder⟩ :=
      retained_weighted_cutoff_envelopes U X hU hα hReg hRM hε hε₁ w hw.1 f
    intro y κ x hx
    let T := physicalScalarDifference S V true κ ∘ₗ G' ∘ₗ Ds1L (a₀ : ℂ) V
    have h := retained_second_difference_from_cutoffs T f w hw hr hScale hSum hσ hB'₀
      (by positivity) A H hAH y x ?_
    · rw [show T f x = D0L (a₀ : ℂ) V (G' (Ds1L (a₀ : ℂ) V f)) κ x by
        simp only [T, LinearMap.comp_apply, physicalScalarDifference_apply]; rfl] at h
      exact h.trans (global_holder_mixed_interior_le y hB₀ hM)
    intro p
    let F (i : Fin 4) := hmulL (determiningCutoff p) (f i)
    have hF (i : Fin 4) (z : Fine) : F i z ∈ G.lieC :=
      (GaugeGroup.lieCSubmodule hG).smul_mem _ (hf i z)
    have h := (hBounds.scalar.sourcePointwise y p x hx true false κ F (A p) (hAH p).1 hF
      (hValue p)).2 (fun i z hz => global_holder_cutoff_supported hε.le hε₁ hRM p (f i) z hz)
      (H p) (hAH p).2.1 (hHolder p)
    rw [physicalScalarDivergence_backward, add_comm (H p)] at h
    exact h
  · exact retained_global_vector_mixed_holder_bounds hG U X hU hα hReg hBounds.vector
      hr hε hε₁ hB₀ hB'₀ hSep hSum hRM false

private theorem holder_spacing_power_comparison {L a σ k : ℝ}
    (hL : 1 ≤ L) (ha : 0 < a) (hk : 0 ≤ k) (hσ : |σ| ≤ k)
    {j j' : ℕ} (hj : |(j : ℝ) - j'| ≤ 1) :
    (a * L^j')^σ ≤ L^k * (a * L^j)^σ := by
  have hL0 : 0 < L := by linarith
  have he (i : ℕ) : (a * L^i)^σ = a^σ * L^((i : ℝ) * σ) := by
    rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
  rw [he, he, mul_left_comm, ← Real.rpow_add hL0]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL ?_) (by positivity)
  have h : ((j' : ℝ) - j) * σ ≤ k := calc
    _ ≤ |((j' : ℝ) - j) * σ| := le_abs_self _
    _ = |(j : ℝ) - j'| * |σ| := by rw [abs_mul, abs_sub_comm]
    _ ≤ 1 * k := mul_le_mul hj hσ (abs_nonneg _) (by norm_num)
    _ = _ := one_mul _
  linarith

private theorem near_holder_weight_order {r k σ : ℝ} (hr : 0 < r)
    (hRM : (S.L : ℝ)^2 ≤ RM) (hk : 0 ≤ k) (hσ : |σ| ≤ k)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (y : Bp S) (z : Fine) (hz : Blocks.dinf z y.1 < 2 * S.L ^ S.toDomSeq.sc y.1) :
    let p : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
    w y * spacing[y]^(-σ) ≤
      ((S.L : ℝ)^k * Real.exp ((r / 8) * (8 * S.L + 2))) * (w p * spacing[p]^(-σ)) := by
  intro p
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hDom : ((S.toDomSeq).L : ℝ)^2 ≤ S.toDomSeq.RM := by
    simpa only [toDomSeq_L, toDomSeq_RM] using hRM
  have hNear := S.toDomSeq.near_scale2 hDom (x := z) (y := y.1) hz
  have hp : S.toDomSeq.sc p.1 = S.toDomSeq.sc z := sc_bc S.toDomSeq z
  have hj : |(S.toDomSeq.sc p.1 : ℝ) - S.toDomSeq.sc y.1| ≤ 1 := by
    rw [hp]
    have h1 : (S.toDomSeq.sc z : ℝ) ≤ S.toDomSeq.sc y.1 + 1 := by exact_mod_cast hNear.1
    have h2 : (S.toDomSeq.sc y.1 : ℝ) ≤ S.toDomSeq.sc z + 1 := by exact_mod_cast hNear.2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hSp := holder_spacing_power_comparison (show 1 ≤ (S.L : ℝ) by linarith)
    (a0_pos S) hk (by rwa [abs_neg] : |-σ| ≤ k) hj
  have hRM' : 2 * (S.L : ℝ) ≤ RM := by nlinarith only [hRM, hL]
  have hz' : (Blocks.dinf z y.1 : ℝ) < 2 * (S.L : ℝ)^S.toDomSeq.sc y.1 := by exact_mod_cast hz
  have hDist : dB S y p ≤ 8 * S.L + 2 := by
    change S.dF y.1 (bc S.toDomSeq z) ≤ _
    linarith only [S.dF_triangle y.1 z (bc S.toDomSeq z), dF_cube_le S hRM' hz', dF_bc_le S z]
  have hW := (hw.2 y p).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left hDist (by positivity : 0 ≤ r / 8))) (hw.1 p).le)
  calc
    _ ≤ (Real.exp ((r / 8) * (8 * S.L + 2)) * w p) *
        ((S.L : ℝ)^k * spacing[p]^(-σ)) :=
      mul_le_mul hW (by simpa only [aB] using hSp)
        (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _)
        (mul_nonneg (Real.exp_pos _).le (hw.1 p).le)
    _ = _ := by ring

theorem retained_local_holder_norm_le {ι : Type} [Finite ι]
    (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ) (hw : ∀ y, 0 ≤ w y)
    (β σ : ℝ) (f : ι → Scalars) (A H : Bp S → ℝ) (M : ℝ)
    (hA : ∀ y, 0 ≤ A y) (hH : ∀ y, 0 ≤ H y)
    (hVal : ∀ y i x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ‖f i x‖ ≤ A y)
    (hDiff : ∀ y i x x' (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 →
      x ≠ x' → Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      ‖Ad (V.hol γ) (f i x') - f i x‖ ≤ ((Blocks.d1 x x' : ℝ) / aB S y)^β * H y)
    (hTotal : ∀ y, w y * spacing[y]^(-σ) * (A y + H y) ≤ M) :
    landauLocalHolderNorm V w β σ f ≤ M := by
  letI : Nonempty (Bp S) := ⟨⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩⟩
  unfold landauLocalHolderNorm
  apply ciSup_le
  intro y
  refine (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
    (mul_nonneg (hw y) (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _))).trans (hTotal y)
  · refine Real.sSup_le ?_ (hA y)
    rintro t ⟨i, x, hx, rfl⟩
    exact hVal y i x (by rwa [Blocks.dinf_comm])
  · refine Real.sSup_le ?_ (hH y)
    rintro t ⟨i, x, x', γ, hx, hx', hne, hlen, hp, rfl⟩
    exact (term_le_iff hne S.Lpos _ _).2
      (hDiff y i x x' γ (by rwa [Blocks.dinf_comm]) (by rwa [Blocks.dinf_comm]) hne hlen hp)

private theorem two_holder_neighbour_factor_le {r : ℝ} (hr : 0 < r) :
    2 * ((S.L : ℝ)^5 * Real.exp (r / 8 * (8 * S.L + 2))) ≤
      retainedHolderNeighbourConstant S r := by
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL1 : (1 : ℝ) ≤ S.L := by linarith
  have h5 : (2 : ℝ) ≤ (S.L : ℝ)^5 := by
    have hh := pow_le_pow_right₀ hL1 (show 1 ≤ 5 by decide)
    norm_num at hh
    linarith
  have hp : 2 * (S.L : ℝ)^5 ≤ (S.L : ℝ)^10 := by
    have h := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ (S.L : ℝ)^5)
    simpa only [← pow_add] using h
  have hl : (S.L : ℝ) + 1 / 4 ≤ (S.L : ℝ)^4 := by
    have hL2 : (S.L : ℝ)^2 ≤ (S.L : ℝ)^4 := pow_le_pow_right₀ hL1 (by decide)
    nlinarith only [hL2, sq_nonneg ((S.L : ℝ) - 2), hL]
  have he : Real.exp (r / 8 * (8 * S.L + 2)) ≤ Real.exp (r * (S.L : ℝ)^4) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hl hr.le])
  unfold retainedHolderNeighbourConstant
  rw [← mul_assoc]
  exact mul_le_mul hp he (Real.exp_pos _).le (by positivity)

set_option maxHeartbeats 2800000 in
-- Telescope along the path using the same enlarged-block scale at each endpoint.
/-- The weighted value and gradient estimates control the local scalar
Hölder norm with the manuscript's neighbour coefficient. -/
theorem retained_global_scalar_field_holder (V : Config N (SequenceAverages.N0 S))
    {r β σ M D : ℝ} (hr : 0 < r) (hRM : (S.L : ℝ)^2 ≤ RM)
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hσ₀ : -4 ≤ σ) (hσ₁ : σ ≤ 3)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (hTr : ∀ y, VectorBlockTransports S V y 2) (f : Scalars)
    (hVal : RetainedWeightedValueBound w σ oneField[f] M)
    (hGrad : RetainedWeightedValueBound w (σ - 1) (D0L (a₀ : ℂ) V f) D) :
    landauLocalHolderNorm V w β σ oneField[f] ≤ 2 * retainedHolderNeighbourConstant S r * (M + D) := by
  let E := (S.L : ℝ)^5 * Real.exp (r / 8 * (8 * S.L + 2))
  let P (y : Bp S) := w y * spacing[y]^(-σ)
  let A (y : Bp S) := E * M / P y
  let H (y : Bp S) := 4 * E * D / P y
  have hSp (y : Bp S) : 0 < spacing[y] := mul_pos (a0_pos S) (aB_pos S y)
  have hP (y : Bp S) : 0 < P y := mul_pos (hw.1 y) (Real.rpow_pos_of_pos (hSp y) _)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hAux : 2 * E ≤ retainedHolderNeighbourConstant S r := two_holder_neighbour_factor_le hr
  have hA (y) : 0 ≤ A y := div_nonneg (mul_nonneg hE hM) (hP y).le
  have hH (y) : 0 ≤ H y := div_nonneg (by positivity) (hP y).le
  have hV (y : Bp S) (z : Fine) (hz : Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1) :
      ‖f z‖ ≤ A y := by
    let p : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
    have hc := near_holder_weight_order hr hRM (by norm_num : (0 : ℝ) ≤ 5)
      (show |σ| ≤ 5 by exact abs_le.2 ⟨by linarith, by linarith⟩) w hw y z
      (by have hh := pow_pos S.Lpos (S.toDomSeq.sc y.1); omega)
    have hb := hVal p () z (mem_blk_bc S z)
    have ht : w p * spacing[p]^(-σ) * ‖f z‖ ≤ M := by
      have hm := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (hSp p).le (-σ))
      have he : spacing[p]^(-σ) * spacing[p]^σ = 1 := by
        rw [← Real.rpow_add (hSp p), neg_add_cancel, Real.rpow_zero]
      calc
        _ = spacing[p]^(-σ) * (w p * ‖f z‖) := by ring
        _ ≤ spacing[p]^(-σ) * (spacing[p]^σ * M) := hm
        _ = _ := by rw [← mul_assoc, he, one_mul]
    apply (le_div_iff₀ (hP y)).2
    calc
      _ = P y * ‖f z‖ := by ring
      _ ≤ (E * (w p * spacing[p]^(-σ))) * ‖f z‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa only [P, E, ← Real.rpow_natCast, Nat.cast_ofNat] using hc
      _ = E * (w p * spacing[p]^(-σ) * ‖f z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hE
  have hDfw (y : Bp S) (z : Fine) (hz : Blocks.dinf z y.1 < 2 * S.L ^ S.toDomSeq.sc y.1)
      (i : Fin 4) : ‖Dfw (a₀ : ℂ) V i f z‖ ≤ (E * D / P y) / spacing[y] := by
    let p : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
    have hc := near_holder_weight_order hr hRM (by norm_num : (0 : ℝ) ≤ 5)
      (show |σ - 1| ≤ 5 by exact abs_le.2 ⟨by linarith, by linarith⟩) w hw y z hz
    have hb := hGrad p i z (mem_blk_bc S z)
    change w p * ‖Dfw (a₀ : ℂ) V i f z‖ ≤ spacing[p]^(σ - 1) * D at hb
    have ht : w p * spacing[p]^(-(σ - 1)) * ‖Dfw (a₀ : ℂ) V i f z‖ ≤ D := by
      have hm := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (hSp p).le (-(σ - 1)))
      have he : spacing[p]^(-(σ - 1)) * spacing[p]^(σ - 1) = 1 := by
        rw [← Real.rpow_add (hSp p), neg_add_cancel, Real.rpow_zero]
      calc
        _ = spacing[p]^(-(σ - 1)) * (w p * ‖Dfw (a₀ : ℂ) V i f z‖) := by ring
        _ ≤ spacing[p]^(-(σ - 1)) * (spacing[p]^(σ - 1) * D) := hm
        _ = _ := by rw [← mul_assoc, he, one_mul]
    have hp : P y * spacing[y] = w y * spacing[y]^(-(σ - 1)) := by
      dsimp only [P]
      rw [mul_assoc, ← Real.rpow_add_one (hSp y).ne']
      congr 2
      ring
    apply (le_div_iff₀ (hSp y)).2
    apply (le_div_iff₀ (hP y)).2
    calc
      _ = (P y * spacing[y]) * ‖Dfw (a₀ : ℂ) V i f z‖ := by ring
      _ ≤ (E * (w p * spacing[p]^(-(σ - 1)))) * ‖Dfw (a₀ : ℂ) V i f z‖ := by
        rw [hp]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa only [E, ← Real.rpow_natCast, Nat.cast_ofNat] using hc
      _ = E * (w p * spacing[p]^(-(σ - 1)) * ‖Dfw (a₀ : ℂ) V i f z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hE
  apply retained_local_holder_norm_le V w (fun y => (hw.1 y).le) β σ oneField[f] A H _ hA hH
  · intro y _ x hx
    exact hV y x hx
  · intro y _ x x' γ hx _ hne hd hp
    have hPref (π : List (Bond (SequenceAverages.N0 S))) (hπ : π <+: γ) (Z : Mat) :
        ‖Ad (1 : Matˣ) (Ad (V.hol π) Z)‖ ≤ 2 * ‖Z‖ := by
      rw [Ad_one]
      have hPth : IsPath x π := by
        obtain ⟨l, hl⟩ := hπ
        exact (isPath_append.mp (hl.symm ▸ hp.1)).1
      exact hTr y x π (Or.inl hx) hPth (hπ.length_le.trans (hp.2.2.trans_le hd)) Z
    have hTele := telescope_le V f γ x 1 hp.1 hPref
    rw [Ad_one, hp.2.1] at hTele
    have hNear (z : Fine) (hz : Blocks.d1 x z ≤ Blocks.d1 x x') :
        Blocks.dinf z y.1 < 2 * S.L ^ S.toDomSeq.sc y.1 := by
      have h1 := Blocks.dinf_triangle z x y.1
      have h2 : Blocks.dinf z x ≤ Blocks.d1 x z := by
        rw [Blocks.dinf_comm]
        exact Blocks.dinf_le_d1 _ _
      omega
    have hTerm (b : Bond (SequenceAverages.N0 S)) (hb : b ∈ γ) :
        ‖bondDiff V f b‖ ≤ 2 * (E * D / P y) / aB S y := by
      have hbsite := hNear b.site (hp.2.2 ▸ (path_ends hp.1 b hb).1)
      have hbplus := hNear b.plus (hp.2.2 ▸ (path_ends hp.1 b hb).2)
      have ha : (a₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (a0_pos S).ne'
      have hEq : bondDiff V f b =
          (a₀ : ℂ) • physicalScalarDifference S V b.pos b.dir f b.site := by
        rw [physicalScalarDifference_apply]
        rcases b with ⟨z, i, d⟩
        cases d <;> simp only [bondDiff, Bond.plus, Config.val, Bool.false_eq_true,
           ite_true, ite_false, Dfw, Dbw, smul_smul, mul_inv_cancel₀ ha, one_smul]
      have hbTr (Z : Mat) : ‖Ad (V.val b) Z‖ ≤ 2 * ‖Z‖ := by
        let p : Bp S := ⟨bc S.toDomSeq b.site, bc_mem_detB S b.site⟩
        have hNear : Blocks.dinf b.site p.1 < S.L ^ S.toDomSeq.sc p.1 := by
          exact_mod_cast dinf_lt_of_blk S (mem_blk_bc S b.site)
        have hLen : [b].length ≤ S.L ^ S.toDomSeq.sc p.1 :=
          Nat.one_le_pow _ _ S.Lpos
        have h := hTr p b.site [b] (Or.inl hNear) (by simp [IsPath]) hLen Z
        simpa [Config.hol] using h
      have hGrad : ‖physicalScalarDifference S V b.pos b.dir f b.site‖ ≤
          2 * ((E * D / P y) / spacing[y]) := by
        rcases b with ⟨z, i, d⟩
        cases d
        · change Blocks.dinf (z - unit (SequenceAverages.N0 S) i) y.1 <
            2 * S.L ^ S.toDomSeq.sc y.1 at hbplus
          rw [physicalScalarDifference_apply]
          change ‖Dbw (a₀ : ℂ) V i f z‖ ≤ _
          rw [Dbw_eq_neg_Ad_Dfw, norm_neg]
          exact (hbTr _).trans (mul_le_mul_of_nonneg_left (hDfw y _ hbplus i) (by norm_num))
        · rw [physicalScalarDifference_apply]
          exact (hDfw y _ hbsite i).trans (by
            have hD' : 0 ≤ (E * D / P y) / spacing[y] :=
              div_nonneg (div_nonneg (mul_nonneg hE hD) (hP y).le) (hSp y).le
            linarith only [hD'])
      rw [hEq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
      exact (mul_le_mul_of_nonneg_left hGrad (a0_pos S).le).trans_eq (by
        field_simp [(a0_pos S).ne', (aB_pos S y).ne'])
    have hSum := List.sum_le_length_nsmul (γ.map fun b => ‖bondDiff V f b‖)
      (2 * (E * D / P y) / aB S y) (fun t ht => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
        exact hTerm b hb)
    rw [List.length_map, nsmul_eq_mul, hp.2.2] at hSum
    let t := (Blocks.d1 x x' : ℝ) / aB S y
    have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le
    have ht₁ : t ≤ 1 := (div_le_one (aB_pos S y)).2 (by dsimp only [aB]; exact_mod_cast hd)
    have htPow : t ≤ t^β := by
      rcases hβ.eq_or_lt with he | hh
      · rwa [← he, Real.rpow_zero]
      · exact LocalLaplacian.rpow_ge_self ht ht₁ hh hβ₁
    calc
      _ ≤ 2 * (↑(Blocks.d1 x x') * (2 * (E * D / P y) / aB S y)) :=
        hTele.trans (mul_le_mul_of_nonneg_left hSum (by norm_num))
      _ = t * H y := by dsimp only [t, H]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right htPow (hH y)
  · intro y
    calc
      _ = E * M + 4 * E * D := by
        change P y * (E * M / P y + 4 * E * D / P y) = _
        field_simp [(hP y).ne']
      _ ≤ 2 * retainedHolderNeighbourConstant S r * (M + D) := by
        have h1 := mul_le_mul_of_nonneg_right hAux hM
        have h2 := mul_le_mul_of_nonneg_right hAux hD
        have h3 := mul_nonneg hE hM
        linarith only [h1, h2, h3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- The source partition uses disjoint blocks; the output cutoff retains its original constant.
private theorem retained_scalar_source_global_cutoff {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r β ε B₀ Bβ B'₀ B'β σ M : ℝ}
    (hP : ScalarPhysicalPropagatorClaims hG ΩD U V r β ε B₀ Bβ B'₀ B'β)
    (hr : 0 < r) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hBβ : 0 ≤ Bβ) (hM : 0 ≤ M) (hσ : |σ| ≤ 4)
    (hScale : 4 * Real.log S.L ≤ r / 8 * RM)
    (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM)
    (hRM : (S.L : ℝ)^2 ≤ RM) (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (f : Forms) (hf : ∀ i z, f i z ∈ G.lieC) (hWeight : RetainedWeightedValueBound w σ f M)
    (y : Bp S) :
    let F := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) ∘ₗ Ds1L (a₀ : ℂ) V
    w y * holderNorm S.L S.k U β oneField[hmulL (determiningCutoff y) (F f)] ≤
      ((S.L : ℝ)^4 * (Bβ * (1 + 2 ^ 15 * (S.L : ℝ)^2)) * S.toContSeq.c1 (1 / 2) (r / 2)) *
        spacing[y]^(σ + (1 - β)) * M := by
  classical
  intro F
  let Z := 2 ^ 15 * (S.L : ℝ)^2
  let center (z : Fine) : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  let fp (p : Bp S) := WalkGSeries.rst center p f
  let Λ (p : Bp S) := spacing[p]^σ * M / w p
  have hSp (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hΛ (p : Bp S) : 0 ≤ Λ p :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (hSp p).le _) hM) (hw.1 p).le
  have hBlock (p : Bp S) (z : Fine) (hp : center z = p) : z ∈ block[p] := by
    have h := congrArg Subtype.val hp
    simpa only [show bc S.toDomSeq z = p.1 from h] using mem_blk_bc S z
  let g (p : Bp S) := hmulL (determiningCutoff y) (F (fp p))
  have hRows (p : Bp S) : holderNorm S.L S.k U β oneField[g p] ≤
      (Bβ * (1 + Z)) * spacing[y]^(1 - β) * Real.exp (-(r * dB S y p)) * Λ p := by
    have hData (i : Fin 4) (z : Fine) : fp p i z ∈ G.lieC := by
      dsimp only [fp, WalkGSeries.rst]
      split_ifs
      · exact hf i z
      · exact (G.lieCSubmodule hG).zero_mem
    have hSupp (i : Fin 4) (z : Fine) (hz : aB S p ≤ (Blocks.dinf z p.1 : ℝ)) :
        fp p i z = 0 :=
      ite_eq_right fun h => (not_lt.mpr hz) (dinf_lt_of_blk S (hBlock p z h))
    have hNorm (i : Fin 4) (z : Fine) : ‖fp p i z‖ ≤ Λ p := by
      dsimp only [fp, WalkGSeries.rst]
      split_ifs with hz
      · exact (le_div_iff₀ (hw.1 p)).mpr
          (by rw [mul_comm]; exact hWeight p i z (hBlock p z hz))
      · rw [norm_zero]; exact hΛ p
    have h := (hP.sourceHolder y p β hβ le_rfl (determiningCutoff y) 1 Z
      (by norm_num) (by dsimp only [Z]; positivity)
      (determiningCutoff_holder_of_separation hRM y hβ hβ₁) false false 0 (fp p) (Λ p)
      (hΛ p) hData hSupp hNorm).1.2
    rw [physicalScalarDivergence_backward] at h
    refine h.trans_eq ?_
    have hSpacing : spacing[y]^(-β) * spacing[y] = spacing[y]^(1 - β) := by
      rw [← Real.rpow_add_one (hSp y).ne']
      congr 1
      ring
    rw [← hSpacing]
    ring
  have hSplit : hmulL (determiningCutoff y) (F f) = ∑ p, g p := by
    conv_lhs => rw [← WalkGSeries.sum_rst center f]
    rw [map_sum, map_sum]
  have hLocal : holderNorm S.L S.k U β oneField[hmulL (determiningCutoff y) (F f)] ≤
      ∑ p : Bp S, (Bβ * (1 + Z)) * spacing[y]^(1 - β) * Real.exp (-(r * dB S y p)) * Λ p := by
    rw [hSplit, show oneField[∑ p, g p] = (fun (_ : Unit) z => ∑ p, g p z) by
      funext i z; rw [Finset.sum_apply]]
    exact (holderNorm_sum_le S Finset.univ g).trans (Finset.sum_le_sum fun p _ => hRows p)
  have hMass (p : Bp S) : w p * Λ p ≤ spacing[p]^σ * M := by
    dsimp only [Λ]
    field_simp [(hw.1 p).ne'] <;> rfl
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hB : 0 ≤ Bβ * (1 + Z) := by dsimp only [Z]; positivity
  have h := GlobalBounds.weighted_kernel_bound (Finset.univ : Finset (Bp S))
    (fun p => S.toDomSeq.sc p.1) (dB S) w Λ
    (δ := r) (θ := r / 8) (B₀ := Bβ * (1 + Z)) (p := 1 - β)
    hL (a0_pos S) S.RMS_pos hScale hσ hB hM (dB_nonneg S)
    (fun p p' => sc_sub_le_dF S p.1 p'.1) hw.2 (fun p => (hw.1 p).le) hΛ
    (fun p _ => by simpa only [mul_comm a₀, aB] using hMass p)
    (y := y) (retained_global_row_sum hr hSum (by linarith : r / 2 ≤ r) y)
    (by simpa only [mul_comm a₀, aB] using hLocal)
  simpa only [Z, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, mul_comm a₀, aB] using h

private theorem near_cutoff_weight_order {r t : ℝ} (hr : 0 < r) (ht : |t| ≤ 4)
    (hRM : (S.L : ℝ)^2 ≤ RM) (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (y p : Bp S) (x : Fine) (hy : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1)
    (hp : p ∈ determiningCubesAt x) :
    w y * spacing[y]^t ≤ retainedHolderNeighbourConstant S r * (w p * spacing[p]^t) := by
  have hp' : Blocks.dinf x p.1 < S.L ^ S.toDomSeq.sc p.1 := (Finset.mem_filter.mp hp).2
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL : (1 : ℝ) ≤ S.L := by linarith
  have hRM2 : 2 * (S.L : ℝ) ≤ RM := by nlinarith only [hRM, hL3]
  have hDom : (S.toDomSeq.L : ℝ) ≤ S.toDomSeq.RM := by
    simp only [toDomSeq_L, toDomSeq_RM]
    linarith
  have hNear (q : Bp S) (hq : Blocks.dinf x q.1 < S.L ^ S.toDomSeq.sc q.1) :
      S.dF q.1 x ≤ 8 * S.L := by
    apply dF_cube_le S hRM2
    have hq' : (Blocks.dinf x q.1 : ℝ) < (S.L : ℝ)^S.toDomSeq.sc q.1 := by exact_mod_cast hq
    exact hq'.trans_le (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hDist : dB S y p ≤ 16 * S.L := by
    change S.dF y.1 p.1 ≤ _
    have h := S.dF_triangle y.1 x p.1
    rw [S.dF_comm x p.1] at h
    linarith only [h, hNear y hy, hNear p hp']
  have hyj := S.toDomSeq.near_scale hDom hy
  have hpj := S.toDomSeq.near_scale hDom hp'
  have hJ : |(S.toDomSeq.sc p.1 : ℝ) - S.toDomSeq.sc y.1| ≤ 2 := by
    have ha : S.toDomSeq.sc p.1 ≤ S.toDomSeq.sc y.1 + 2 := by omega
    have hb : S.toDomSeq.sc y.1 ≤ S.toDomSeq.sc p.1 + 2 := by omega
    have ha' : (S.toDomSeq.sc p.1 : ℝ) ≤ S.toDomSeq.sc y.1 + 2 := by exact_mod_cast ha
    have hb' : (S.toDomSeq.sc y.1 : ℝ) ≤ S.toDomSeq.sc p.1 + 2 := by exact_mod_cast hb
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hPower : (S.L : ℝ)^(4 * |(S.toDomSeq.sc p.1 : ℝ) - S.toDomSeq.sc y.1|) ≤
      (S.L : ℝ)^10 := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hL
    norm_num
    linarith
  have hSpace : spacing[y]^t ≤ (S.L : ℝ)^10 * spacing[p]^t := by
    have h := (GlobalBounds.rpow_scale_le hL (a0_pos S) ht
      (S.toDomSeq.sc p.1) (S.toDomSeq.sc y.1)).trans
      (mul_le_mul_of_nonneg_right hPower
        (Real.rpow_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg S.L) _) (a0_pos S).le) _))
    simpa only [mul_comm a₀, aB] using h
  have hL4 : 2 * (S.L : ℝ) ≤ (S.L : ℝ)^4 := by
    have hL2 : (S.L : ℝ)^2 ≤ (S.L : ℝ)^4 := pow_le_pow_right₀ hL (by decide)
    nlinarith only [hL2, mul_nonneg (show 0 ≤ (S.L : ℝ) by positivity) (show 0 ≤ (S.L : ℝ) - 2 by linarith)]
  have hWeight : w y ≤ Real.exp (r * (S.L : ℝ)^4) * w p := by
    apply (hw.2 y p).trans
    apply mul_le_mul_of_nonneg_right _ (hw.1 p).le
    apply Real.exp_le_exp.2
    linarith only [mul_le_mul_of_nonneg_left hDist (by positivity : 0 ≤ r / 8),
      mul_le_mul_of_nonneg_left hL4 hr.le]
  calc
    _ ≤ (Real.exp (r * (S.L : ℝ)^4) * w p) * ((S.L : ℝ)^10 * spacing[p]^t) :=
      mul_le_mul hWeight hSpace (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _)
        (mul_nonneg (Real.exp_pos _).le (hw.1 p).le)
    _ = _ := by unfold retainedHolderNeighbourConstant; ring

private theorem normalize_weighted_value {a q w v M : ℝ} (ha : 0 < a)
    (h : w * v ≤ a^q * M) : w * a^(-q) * v ≤ M := by
  calc
    _ = a^(-q) * (w * v) := by ring
    _ ≤ a^(-q) * (a^q * M) := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha.le _)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Each pair uses the uncut value bound once and only the cutoffs active at its endpoints.
private theorem retained_scalar_source_holder_from_cutoffs
    (U : Config N (SequenceAverages.N0 S)) (X : Forms) {α r β s M₀ M₁ : ℝ}
    (hU : ∀ μ x, (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hα : 32 * S.L * α ≤ 1) (hReg : RegA S.toDomSeq X α)
    (hr : 0 < r) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hs : |s| ≤ 5) (hsβ : |s - β| ≤ 4)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hRM : (S.L : ℝ)^2 ≤ RM)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w) (f : Scalars)
    (hVal : RetainedWeightedValueBound w s oneField[f] M₀)
    (hCut : ∀ p, w p * holderNorm S.L S.k U β oneField[hmulL (determiningCutoff p) f] ≤
      spacing[p]^(s - β) * M₁) :
    landauLocalHolderNorm (expMul 1 X U) w β s oneField[f] ≤
      retainedHolderNeighbourConstant S r * (M₀ + 96 * M₁) := by
  classical
  let V := expMul 1 X U
  let E := retainedHolderNeighbourConstant S r
  let E₀ := (S.L : ℝ)^5 * Real.exp (r / 8 * (8 * S.L + 2))
  let P (y : Bp S) := w y * spacing[y]^(-s)
  let A (y : Bp S) := E₀ * M₀ / P y
  let D (y : Bp S) := E * M₁ / P y
  let g (p : Bp S) := hmulL (determiningCutoff p) f
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL : (1 : ℝ) ≤ S.L := by linarith
  have hRM1 : (S.L : ℝ) ≤ RM := by nlinarith only [hRM, hL3]
  have hRM3 : 3 * (S.toDomSeq.L : ℝ) ≤ S.toDomSeq.RM := by
    simp only [toDomSeq_L, toDomSeq_RM]
    nlinarith only [hRM, hL3]
  have hSp (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hP (y : Bp S) : 0 < P y := mul_pos (hw.1 y) (Real.rpow_pos_of_pos (hSp y) _)
  have hE : 0 ≤ E := by dsimp only [E, retainedHolderNeighbourConstant]; positivity
  have hE₀ : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hA (y : Bp S) : 0 ≤ A y := div_nonneg (mul_nonneg hE₀ hM₀) (hP y).le
  have hD (y : Bp S) : 0 ≤ D y := div_nonneg (mul_nonneg hE hM₁) (hP y).le
  have hLocal (y : Bp S) (x : Fine) (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) :
      ‖f x‖ ≤ A y := by
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have h := near_holder_weight_order hr hRM (by norm_num : (0 : ℝ) ≤ 5) hs w hw y x
      (by have hh := pow_pos S.Lpos (S.toDomSeq.sc y.1); omega)
    have hc : P y ≤ E₀ * (w p * spacing[p]^(-s)) := by
      simpa only [P, E₀, ← Real.rpow_natCast, Nat.cast_ofNat] using h
    have hv := normalize_weighted_value (hSp p) (hVal p () x (mem_blk_bc S x))
    apply (le_div_iff₀ (hP y)).2
    calc
      _ = P y * ‖f x‖ := by ring
      _ ≤ (E₀ * (w p * spacing[p]^(-s))) * ‖f x‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ = E₀ * (w p * spacing[p]^(-s) * ‖f x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv hE₀
  have hZ (p : Bp S) (x : Fine) (hx : p ∉ determiningCubesAt x) : g p x = 0 := by
    apply global_holder_cutoff_supported hβ hβ₁ hRM
    have hd : S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf x p.1 := by
      simpa only [determiningCubesAt, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hx
    dsimp only [aB]
    exact_mod_cast hd
  have hPartition (x : Fine) : f x = ∑ p, g p x := by
    change f x = ∑ p, (determiningCutoff p x : ℂ) • f x
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, determiningCutoff_sum, Complex.ofReal_one, one_smul]
  apply retained_local_holder_norm_le V w (fun y => (hw.1 y).le) β s oneField[f] A
    (fun y => A y + 96 * D y) _ hA (fun y => add_nonneg (hA y) (mul_nonneg (by norm_num) (hD y)))
  · intro y _ x hx
    exact hLocal y x hx
  · intro y _ x x' γ hx hx' hne hd hp
    let τ := (Blocks.d1 x x' : ℝ) / aB S y
    let I := determiningCubesAt (S := S) x ∪ determiningCubesAt (S := S) x'
    have hτ : 0 < τ := div_pos (by exact_mod_cast d1_pos hne) (aB_pos S y)
    have hτ₁ : τ ≤ 1 := (div_le_one (aB_pos S y)).2 (by dsimp only [aB]; exact_mod_cast hd)
    have hτβ : τ ≤ τ^β := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hτ hτ₁ hβ₁
    have hRatio : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^S.k)^β = τ^β * spacing[y]^β := by
      have hTop : 0 < (S.L : ℝ)^S.k := by positivity
      have hBase : (Blocks.d1 x x' : ℝ) / (S.L : ℝ)^S.k =
          τ * (((S.L : ℝ)^S.k) / aB S y)⁻¹ := by
        dsimp only [τ]
        field_simp [hTop.ne', (aB_pos S y).ne']
      have hRatio₀ := div_nonneg hTop.le (aB_pos S y).le
      rw [hBase, Real.mul_rpow hτ.le (inv_nonneg.mpr hRatio₀), Real.inv_rpow hRatio₀,
        ← Real.rpow_neg hRatio₀, holder_global_spacing_factor, neg_neg]
    have hBound (p : Bp S) (hp' : p ∈ I) :
        spacing[y]^β * holderNorm S.L S.k U β oneField[g p] ≤ D y := by
      have hWeight : w y * spacing[y]^(-(s - β)) ≤ E * (w p * spacing[p]^(-(s - β))) := by
        have hs' : |-(s - β)| ≤ 4 := by rwa [abs_neg]
        rcases Finset.mem_union.mp hp' with hh | hh
        · exact near_cutoff_weight_order hr hs' hRM w hw y p x hx hh
        · exact near_cutoff_weight_order hr hs' hRM w hw y p x' hx' hh
      have hNorm := normalize_weighted_value (hSp p) (hCut p)
      have hPower : P y * spacing[y]^β = w y * spacing[y]^(-(s - β)) := by
        dsimp only [P]
        rw [mul_assoc, ← Real.rpow_add (hSp y)]
        congr 2
        ring
      apply (le_div_iff₀ (hP y)).2
      calc
        _ = (P y * spacing[y]^β) * holderNorm S.L S.k U β oneField[g p] := by ring
        _ ≤ (E * (w p * spacing[p]^(-(s - β)))) * holderNorm S.L S.k U β oneField[g p] := by
          rw [hPower]
          exact mul_le_mul_of_nonneg_right hWeight holderNorm_nonneg
        _ = E * (w p * spacing[p]^(-(s - β)) * holderNorm S.L S.k U β oneField[g p]) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hNorm hE
    have hTopLen : Blocks.d1 x x' ≤ S.L ^ S.k :=
      hd.trans (Nat.pow_le_pow_right S.Lpos (S.toDomSeq.sc_le y.1))
    have hEach (p : Bp S) (hp' : p ∈ I) : ‖Ad (U.hol γ) (g p x') - g p x‖ ≤ τ^β * D y := by
      have h := norm_sub_le_holderNorm (U := U) (β := β) (f := oneField[g p])
        S.Lpos () hne hTopLen hp
      rw [hRatio, mul_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hBound p hp') (Real.rpow_nonneg hτ.le _))
    have hCount : (I.card : ℝ) ≤ 96 := by
      have h := Finset.card_union_le (determiningCubesAt (S := S) x) (determiningCubesAt (S := S) x')
      exact_mod_cast (h.trans (Nat.add_le_add (determiningCubesAt_card hRM1 x) (determiningCubesAt_card hRM1 x')))
    have hsum : Ad (U.hol γ) (f x') - f x = ∑ p ∈ I, (Ad (U.hol γ) (g p x') - g p x) := by
      rw [hPartition x, hPartition x', Ad_sum, ← Finset.sum_sub_distrib]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp' => ?_
      rw [hZ p x (fun h => hp' (Finset.mem_union.mpr (Or.inl h))),
        hZ p x' (fun h => hp' (Finset.mem_union.mpr (Or.inr h)))]
      simp [Ad]
    have hUdiff : ‖Ad (U.hol γ) (f x') - f x‖ ≤ τ^β * (96 * D y) := by
      rw [hsum]
      calc
        _ ≤ ∑ p ∈ I, ‖Ad (U.hol γ) (g p x') - g p x‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ I, τ^β * D y := Finset.sum_le_sum hEach
        _ = (I.card : ℝ) * (τ^β * D y) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 96 * (τ^β * D y) :=
          mul_le_mul_of_nonneg_right hCount (mul_nonneg (Real.rpow_nonneg hτ.le _) (hD y))
        _ = _ := by ring
    have hAnchor : y.1 ∈ S.toDomSeq.Ω (S.toDomSeq.sc y.1) := (S.toDomSeq.mem_iff _ _).2 le_rfl
    have hT := (transports_near S.toDomSeq normLike_opNorm hRM3 X U hU hα hReg
      (S.toDomSeq.sc_le y.1) hp.1 (hp.2.2.trans_le hd) (Or.inl rfl) hAnchor hx.le (f x')).2
    rw [hp.2.2] at hT
    have hα₀ := alpha_nonneg S.toDomSeq hReg
    have hK : 12 * (S.L : ℝ) * α ≤ 1 := by
      nlinarith only [hα, mul_nonneg (Nat.cast_nonneg S.L) hα₀]
    have hVdiff : ‖Ad (V.hol γ) (f x') - Ad (U.hol γ) (f x')‖ ≤ τ^β * A y := by
      calc
        _ ≤ (12 * (S.L : ℝ) * α) * τ * ‖f x'‖ := hT
        _ ≤ 1 * τ^β * A y := by
          apply mul_le_mul _ (hLocal y x' hx') (norm_nonneg _) (by positivity)
          exact mul_le_mul hK hτβ hτ.le (by norm_num)
        _ = _ := by rw [one_mul]
    calc
      _ ≤ ‖Ad (V.hol γ) (f x') - Ad (U.hol γ) (f x')‖ + ‖Ad (U.hol γ) (f x') - f x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ τ^β * A y + τ^β * (96 * D y) := add_le_add hVdiff hUdiff
      _ = _ := by ring
  · intro y
    change P y * (A y + (A y + 96 * D y)) ≤ E * (M₀ + 96 * M₁)
    calc
      _ = (2 * E₀) * M₀ + 96 * (E * M₁) := by
        dsimp only [A, D]
        field_simp [(hP y).ne']
        <;> ring
      _ ≤ E * M₀ + 96 * (E * M₁) :=
        add_le_add (mul_le_mul_of_nonneg_right (two_holder_neighbour_factor_le hr) hM₀) le_rfl
      _ = _ := by ring

set_option maxHeartbeats 2800000 in
-- Elaborate the shared physical-block estimates at the scalar and vector operator types.
/-- The weighted second differences and both local Hölder bounds with the
manuscript constants, including full fine-torus divergence sources. -/
theorem retained_global_holder : RetainedGlobalHolderTheorem (N := N) (S := S) := by
  intro G hG ΩD U X α r β ε B₀ Bβ B'₀ B'β hU hα hReg hBounds
    hr hβ hβ₁ hε hε₁ hB₀ hBβ hB'₀ hSep hSum hRM
  let V := expMul 1 X U
  let B := retainedGlobalBoundConstant S r B₀
  let c := S.toContSeq.c1 (1 / 2) (r / 2)
  let Z := 2 ^ 15 * (S.L : ℝ)^2
  let K := (S.L : ℝ)^4 * (Bβ * (1 + Z)) * c
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL : (1 : ℝ) ≤ S.L := by linarith
  have hRM3 : 3 * (S.L : ℝ) ≤ RM := by nlinarith only [hRM, hL3]
  have hScale : 4 * Real.log S.L ≤ r / 8 * RM := by
    have h := (div_le_iff₀ hr).1 hSep
    linarith only [h]
  have hB : 0 ≤ B := by dsimp only [B, retainedGlobalBoundConstant, Summation.ContSeq.c1]; positivity
  have hK : 0 ≤ K := by dsimp only [K, Z, c, Summation.ContSeq.c1]; positivity
  have hSize : 96 * (S.L : ℝ)^4 ≤ 2^7 * (S.L : ℝ)^6 := by
    calc
      _ ≤ 96 * (S.L : ℝ)^6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hCoeff : retainedHolderNeighbourConstant S r * (B + 96 * K) ≤
      retainedGlobalSourceHolderConstant S r B₀ Bβ := by
    unfold retainedGlobalSourceHolderConstant
    apply mul_le_mul_of_nonneg_left _ (by unfold retainedHolderNeighbourConstant; positivity)
    apply add_le_add (le_mul_of_one_le_left hB (by linarith only [(Real.exp_pos r).le]))
    calc
      _ = (96 * (S.L : ℝ)^4) * ((1 + Z) * c * Bβ) := by dsimp only [K]; ring
      _ ≤ (2^7 * (S.L : ℝ)^6) * ((1 + Z) * c * Bβ) :=
        mul_le_mul_of_nonneg_right hSize (by dsimp only [Z, c, Summation.ContSeq.c1]; positivity)
      _ = _ := by dsimp only [Z, c]; ring
  refine ⟨retained_global_mixed_holder_bounds hG U X hU hα hReg hBounds
    hr hε hε₁ hB₀ hB'₀ hSep hSum hRM, ?_, ?_⟩
  · intro w hw σ hσ₀ hσ₁ f M hM hf hWeight G'
    have hσ : |σ| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have hs : |σ + 1| ≤ 5 := abs_le.2 ⟨by linarith, by linarith⟩
    have hsβ : |σ + 1 - β| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
    let F := G' (Ds1L (a₀ : ℂ) V f)
    have hValue : RetainedWeightedValueBound w (σ + 1) oneField[F] (B * M) :=
      (retained_global_bounds hG hBounds hr hB₀ hSep hSum).1.scalarDivergence
        w hw σ hσ f M hM hf hWeight
    have hCut (p : Bp S) : w p * holderNorm S.L S.k U β oneField[hmulL (determiningCutoff p) F] ≤
        spacing[p]^(σ + 1 - β) * (K * M) := by
      have h := retained_scalar_source_global_cutoff hG hBounds.scalar hr hβ.le hβ₁.le
        hBβ hM hσ hScale hSum hRM w hw f hf hWeight p
      exact h.trans_eq (by
        rw [show σ + (1 - β) = σ + 1 - β by ring]
        dsimp only [K, Z, c]
        ring)
    refine (retained_scalar_source_holder_from_cutoffs U X hU hα hReg hr hβ.le hβ₁.le
      hs hsβ (mul_nonneg hB hM) (mul_nonneg hK hM) hRM w hw F hValue hCut).trans ?_
    calc
      _ = (retainedHolderNeighbourConstant S r * (B + 96 * K)) * M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff hM
  · intro w hw σ hσ₀ hσ₁ f M D hM hD hVal hGrad
    exact retained_global_scalar_field_holder V hr hRM hβ.le hβ₁.le hσ₀ hσ₁ hM hD w hw
      (vectorBlockTransports_expMul hRM3 X U hU hα hReg) f hVal hGrad

end

end CoreLean.WalkLocal
