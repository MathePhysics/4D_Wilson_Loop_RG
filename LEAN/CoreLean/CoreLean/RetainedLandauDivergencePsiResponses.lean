import CoreLean.RetainedLandauDivergenceScalarHolder
import CoreLean.RetainedLandauDivergenceRecoverHolder
import CoreLean.RetainedGlobalBounds

/-! The local scalar Green responses entering the scalar part of the Landau vertex. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds SmallFieldBlocks Transports
  PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => SequenceAverages.a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a₀ * aB S y)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

private theorem landau_value_source_block_order {ι : Type*} [Finite ι]
    (w : Bp S → ℝ) (σ : ℝ) (f : ι → Scalars) {M : ℝ}
    (hNorm : landauValueNorm w σ f ≤ M) (y : Bp S) (i : ι) (x : Fine) (hx : x ∈ block[y]) :
    w y * ‖f i x‖ ≤ spacing[y]^σ * M := by
  have he : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
  have hw : landauSiteWeight w x = w y := congrArg w (Subtype.ext he)
  have ha : vectorBlockSpacing S x = spacing[y] := by
    unfold vectorBlockSpacing aB
    rw [← he, sc_bc]
  have h := (landauValue_sample_le w σ f i x).trans hNorm
  rw [hw, ha, Real.rpow_neg (mul_nonneg (a0_pos S).le (aB_pos S y).le)] at h
  have ha : 0 < spacing[y]^σ := Real.rpow_pos_of_pos (mul_pos (a0_pos S) (aB_pos S y)) _
  have he : (spacing[y]^σ)⁻¹ * (w y * ‖f i x‖) ≤ M :=
    (le_of_eq (by ring :
      (spacing[y]^σ)⁻¹ * (w y * ‖f i x‖) = w y * (spacing[y]^σ)⁻¹ * ‖f i x‖)).trans h
  calc
    _ = spacing[y]^σ * ((spacing[y]^σ)⁻¹ * (w y * ‖f i x‖)) := by
      rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left he ha.le

set_option maxRecDepth 4096 in
/-- Recover the uncut local Hölder bound of the scalar Green response
to a divergence of order minus three in an arbitrary weight. -/
theorem retained_landau_scalar_divergence_localHolder {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε β B₀ Bβ B'₀ B'β c M : ℝ}
    (hP : ScalarPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w) (hρ : 0 ≤ ρ)
    (hScale : 4 * Real.log S.L ≤ ρ * RM) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hβ₀ : β ≤ β₀)
    (hBβ : 0 ≤ Bβ) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r - 2 * ρ) * dB S y p))) ≤ c)
    (hTrans : ∀ y, VectorBlockTransports S V y 2)
    (f : Forms) (hf : ∀ i z, f i z ∈ G.lieC)
    (hNorm : landauValueNorm w (-3) f ≤ M) :
    let F := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) ∘ₗ Ds1L (aC S) V
    let C := (S.L : ℝ)^(4 : ℝ) * Bβ * (1 + 2 ^ 15 * (S.L : ℝ)^2) * c
    let D := (48 + 288 * (S.L : ℝ)) * ((S.L : ℝ)^2 * Real.exp (ρ * (16 * S.L)))
    landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => F f) ≤ D * C * M := by
  intro F C D
  have h := retained_landau_scalar_divergence_cutoff_weighted hG hP w hw hScale hRM hβ hβ₁ hβ₀
    hBβ hM hSum f hf (landau_value_source_block_order w (-3) f hNorm)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have h' := retained_landau_localHolder_of_cutoffs V hρ hβ hβ₁ (mul_nonneg hC hM) hRM w hw hTrans (F f) h
  exact h'.trans_eq (by dsimp only [D]; ring)

set_option maxRecDepth 4096 in
/-- Value and signed-gradient envelopes of orders minus two and minus
three bound the scalar local order-minus-two Hölder norm. -/
theorem retained_landau_order_two_localHolder_of_gradient
    (V : Config N (SequenceAverages.N0 S)) {ρ β M : ℝ}
    (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hM : 0 ≤ M)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w)
    (hTrans : ∀ y, VectorBlockTransports S V y 2) (f : Scalars)
    (hValue : ∀ x, landauSiteWeight w x * vectorBlockSpacing S x^2 * ‖f x‖ ≤ M)
    (hGrad : ∀ b κ x, landauSiteWeight w x * vectorBlockSpacing S x^3 *
      ‖physicalScalarDifference S V b κ f x‖ ≤ M) :
    landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => f) ≤
      3 * ((S.L : ℝ)^3 * Real.exp (ρ * (8 * S.L + 2))) * M := by
  letI : Nonempty (Bp S) := ⟨⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩⟩
  unfold landauLocalHolderNorm
  apply ciSup_le
  intro y
  let E := (S.L : ℝ)^3 * Real.exp (ρ * (8 * S.L + 2))
  let D := E * M / (w y * spacing[y]^2)
  have hW : 0 < w y * spacing[y]^2 := mul_pos (hw.1 y) (pow_pos (mul_pos (a0_pos S) (aB_pos S y)) 2)
  have hD : 0 ≤ D := div_nonneg (mul_nonneg (by dsimp only [E]; positivity) hM) hW.le
  obtain ⟨hV, hH⟩ := retained_landau_scalar_local_holder_of_gradient V hρ hβ hβ₁ hM hRM
    w hw y (hTrans y) f 2 (by norm_num) hValue hGrad
  have hSup : sSup {t | ∃ x : Fine, Blocks.dinf y.1 x < S.L^S.toDomSeq.sc y.1 ∧ t = ‖f x‖} ≤ D := by
    refine Real.sSup_le ?_ hD
    rintro t ⟨x, hx, rfl⟩
    exact hV x (by rwa [Blocks.dinf_comm])
  have hMod : sSup {t | ∃ (x x' : Fine) (path : List (Bond (SequenceAverages.N0 S))),
      Blocks.dinf y.1 x < S.L^S.toDomSeq.sc y.1 ∧ Blocks.dinf y.1 x' < S.L^S.toDomSeq.sc y.1 ∧ x ≠ x' ∧
      Blocks.d1 x x' ≤ S.L^S.toDomSeq.sc y.1 ∧ IsShortest x x' path ∧
      t = ((Blocks.d1 x x' : ℝ) / aB S y)^(-β) * ‖Ad (V.hol path) (f x') - f x‖} ≤ 2 * D := by
    refine Real.sSup_le ?_ (by positivity)
    rintro t ⟨x, x', path, hx, hx', hne, hd, hp, rfl⟩
    apply (term_le_iff hne S.Lpos _ _).mpr
    exact (hH x x' path (by rwa [Blocks.dinf_comm]) hd hp).trans_eq (by dsimp only [aB, D, E]; ring)
  simp only [Set.mem_setOf_eq, exists_const, show -(-2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left (add_le_add hSup hMod) hW.le).trans_eq ?_
  dsimp only [D]
  rw [div_eq_mul_inv]
  calc
    _ = 3 * E * M * ((w y * spacing[y]^2) * (w y * spacing[y]^2)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hW.ne', mul_one]

private theorem landau_center_spacing (x : Fine) :
    vectorBlockSpacing S x = spacing[⟨bc S.toDomSeq x, bc_mem_detB S x⟩] := by
  unfold vectorBlockSpacing aB
  rw [sc_bc]

private theorem landau_value_of_decay {a z M : ℝ} (ha : 0 < a) (k : ℕ)
    (h : z ≤ a^(-(k : ℝ)) * M) : a^k * z ≤ M := by
  rw [Real.rpow_neg_natCast, zpow_neg, zpow_natCast] at h
  exact (le_inv_mul_iff₀ (pow_pos ha k)).mp h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Combine the scalar value and both signed derivative responses before localizing.
/-- The scalar Green response to an order-minus-four value source has
local Hölder order minus two in the arbitrary Landau weight. -/
theorem retained_landau_scalar_value_localHolder {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε β B₀ Bβ B'₀ B'β c M : ℝ}
    (hP : ScalarPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w) (hρ : 0 ≤ ρ)
    (hScale : 4 * Real.log S.L ≤ ρ * RM) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hB₀ : 0 ≤ B₀) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r - 2 * ρ) * dB S y p))) ≤ c)
    (hTrans : ∀ y, VectorBlockTransports S V y 2)
    (f : Scalars) (hf : ∀ z, f z ∈ G.lieC)
    (hNorm : landauValueNorm w (-4) (fun (_ : Unit) => f) ≤ M) :
    let F := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    let B := (S.L : ℝ)^(4 : ℝ) * B₀ * c
    landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => F f) ≤
      3 * ((S.L : ℝ)^3 * Real.exp (ρ * (8 * S.L + 2))) * (B * M) := by
  intro F B
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hF (x : Fine) :=
    retained_landau_scalar_green_weighted hG hP w hw hScale (by norm_num : |(-4 : ℝ)| ≤ 4)
      hB₀ hM ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ x (mem_blk_bc S x) (hSum _) f hf
      (fun p z hz => landau_value_source_block_order w (-4) (fun (_ : Unit) => f) hNorm p () z hz)
  refine retained_landau_order_two_localHolder_of_gradient V hρ hβ hβ₁ (mul_nonneg hB hM)
    hRM w hw hTrans (F f) ?_ ?_
  · intro x
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have h := (hF x).1
    rw [show (-4 : ℝ) + 2 = -(2 : ℕ) by norm_num] at h
    rw [landau_center_spacing]
    change w y * spacing[y]^2 * ‖F f x‖ ≤ _
    calc
      _ = spacing[y]^2 * (w y * ‖F f x‖) := by ring
      _ ≤ _ := landau_value_of_decay (mul_pos (a0_pos S) (aB_pos S y)) 2
        (h.trans_eq (by ring))
  · intro b κ x
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have h := (hF x).2.1 b κ
    rw [show (-4 : ℝ) + 1 = -(3 : ℕ) by norm_num] at h
    rw [landau_center_spacing]
    change w y * spacing[y]^3 * ‖physicalScalarDifference S V b κ (F f) x‖ ≤ _
    calc
      _ = spacing[y]^3 * (w y * ‖physicalScalarDifference S V b κ (F f) x‖) := by ring
      _ ≤ _ := landau_value_of_decay (mul_pos (a0_pos S) (aB_pos S y)) 3
        (h.trans_eq (by ring))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
-- Obtain the backward projection derivative from the adjacent forward derivative.
/-- The supported scalar projection maps weighted order-minus-two
values to the local Hölder norm in the manuscript's Landau weight. -/
theorem retained_landau_scalar_projection_localHolder {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    {r β B₀ c M : ℝ} (hr : 0 < r)
    (hP : RetainedProjectionKernelClaims hG V ΩD r B₀)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hB₀ : 0 ≤ B₀) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * (r / 8)) * dB S y p))) ≤ c)
    (hTrans : ∀ y, VectorBlockTransports S V y 2)
    (f : Scalars) (hf : ∀ z, f z ∈ G.lieC)
    (hNorm : landauValueNorm w (-2) (fun (_ : Unit) => f) ≤ M) :
    let P := PsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    let Bg := (S.L : ℝ)^(4 : ℝ) * B₀ * c
    let EL := (S.L : ℝ)^10 * Real.exp (r * (S.L : ℝ)^4)
    landauLocalHolderNorm V w β (-2) (fun (_ : Unit) => P f) ≤ 4 * EL * Bg * M := by
  intro P Bg EL
  let ρ := r / 8
  let a := vectorBlockSpacing S
  let center (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let F := 2 * (S.L : ℝ)^3 * Real.exp (6 * ρ)
  let E := (S.L : ℝ)^3 * Real.exp (ρ * (8 * S.L + 2))
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hBg : 0 ≤ Bg := by dsimp only [Bg]; positivity
  have hOrder (p : Bp S) (z : Fine) (hz : z ∈ block[p]) : w p * ‖f z‖ ≤ spacing[p]^(-2 : ℝ) * M :=
    landau_value_source_block_order w (-2) (fun (_ : Unit) => f) hNorm p () z hz
  have hVal (x : Fine) : landauSiteWeight w x * a x^2 * ‖P f x‖ ≤ Bg * M := by
    let y := center x
    have h := retained_landau_scalar_projection_weighted hG hP w hw hScale
      (by norm_num : |(-2 : ℝ)| ≤ 4) hB₀ hM y x (mem_blk_bc S x) (hSum y) f hf hOrder
    dsimp only [a]
    rw [landau_center_spacing]
    change w y * spacing[y]^2 * ‖P f x‖ ≤ _
    calc
      _ = spacing[y]^2 * (w y * ‖P f x‖) := by ring
      _ ≤ _ := landau_value_of_decay (mul_pos (a0_pos S) (aB_pos S y)) 2
        (h.trans_eq (by dsimp only [Bg]; ring))
  have hForward (κ : Fin 4) (x : Fine) : landauSiteWeight w x * a x^3 *
      ‖Dfw (aC S) V κ (P f) x‖ ≤ Bg * M := by
    let y := center x
    have h := retained_projection_gradient_in_weight hG hP w hw hScale
      (by norm_num : |(-2 : ℝ)| ≤ 4) hB₀ hM y x (mem_blk_bc S x) κ (hSum y) f hf hOrder
    rw [show (-2 : ℝ) - 1 = -(3 : ℕ) by norm_num] at h
    dsimp only [a]
    rw [landau_center_spacing]
    change w y * spacing[y]^3 * ‖Dfw (aC S) V κ (P f) x‖ ≤ _
    calc
      _ = spacing[y]^3 * (w y * ‖Dfw (aC S) V κ (P f) x‖) := by ring
      _ ≤ _ := landau_value_of_decay (mul_pos (a0_pos S) (aB_pos S y)) 3
        (h.trans_eq (by ring))
  have hBackward (κ : Fin 4) (x : Fine) : landauSiteWeight w x * a x^3 *
      ‖Dbw (aC S) V κ (P f) x‖ ≤ F * (Bg * M) := by
    let z := x - unit _ κ
    let y := center x
    let g := Dfw (aC S) V κ (P f) z
    obtain ⟨hWt, hSp⟩ := landau_near_weight_spacing hρ hRM w hw x z
      ((d1_sub_unit_le x κ).trans (by norm_num))
    have hInside : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := by
      have h := dinf_lt_of_blk S (mem_blk_bc S x)
      exact_mod_cast h
    have hLen : ([⟨x, κ, false⟩] : List (Bond (SequenceAverages.N0 S))).length ≤
        S.L ^ S.toDomSeq.sc y.1 := by
      simp only [List.length_singleton]
      exact pow_pos S.Lpos _
    have hT : ‖Dbw (aC S) V κ (P f) x‖ ≤ 2 * ‖g‖ := by
      rw [Dbw_eq_neg_Ad_Dfw, norm_neg]
      simpa [Config.hol] using hTrans y x [⟨x, κ, false⟩] (Or.inl hInside)
        ⟨rfl, trivial⟩ hLen g
    calc
      _ ≤ (Real.exp (6 * ρ) * landauSiteWeight w z) * ((S.L : ℝ) * a z)^3 * (2 * ‖g‖) := by
        apply mul_le_mul _ hT (norm_nonneg _) _
        · exact mul_le_mul hWt (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le hSp 3)
            (pow_nonneg (vectorBlockSpacing_pos S x).le _)
            (mul_nonneg (Real.exp_pos _).le (hw.1 _).le)
        · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hw.1 _).le)
            (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (vectorBlockSpacing_pos S z).le) _)
      _ = F * (landauSiteWeight w z * a z^3 * ‖g‖) := by dsimp only [F]; rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hForward κ z) (by dsimp only [F]; positivity)
  have hF : 1 ≤ F := by
    dsimp only [F]
    have h := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL : 1 ≤ (S.L : ℝ)^3)
      (Real.one_le_exp (show 0 ≤ 6 * ρ by positivity))
    nlinarith only [h]
  have hBase : 0 ≤ Bg * M := by dsimp only [Bg]; positivity
  have hGrow : Bg * M ≤ F * (Bg * M) := le_mul_of_one_le_left hBase hF
  have h := retained_landau_order_two_localHolder_of_gradient V hρ hβ hβ₁
    (mul_nonneg (zero_le_one.trans hF) hBase) hRM w hw hTrans (P f)
    (fun x => (hVal x).trans hGrow) (fun b κ x => by
      rw [physicalScalarDifference_apply]
      cases b
      · exact hBackward κ x
      · exact (hForward κ x).trans hGrow)
  refine h.trans ?_
  have hPow : (2 : ℝ) ≤ (S.L : ℝ)^4 := (show (2 : ℝ) ≤ S.L by linarith).trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ 4 by norm_num))
  have hPoly : 6 * (S.L : ℝ)^6 ≤ 4 * (S.L : ℝ)^10 := by
    rw [show 10 = 6 + 4 by norm_num, pow_add]
    have hh : 6 ≤ 4 * (S.L : ℝ)^4 := by linarith only [hPow]
    exact (mul_le_mul_of_nonneg_right hh (pow_nonneg (Nat.cast_nonneg _) _)).trans_eq (by ring)
  have hRate : ρ * (8 * S.L + 8) ≤ r * (S.L : ℝ)^4 := by
    have h₁ : (S.L : ℝ)^2 ≤ (S.L : ℝ)^4 := pow_le_pow_right₀ hL (by norm_num)
    have h₂ : (S.L : ℝ) + 1 ≤ (S.L : ℝ)^4 := by
      nlinarith only [h₁, hL3, sq_nonneg ((S.L : ℝ) - 2)]
    dsimp only [ρ]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hr.le]
  change 3 * E * (F * (Bg * M)) ≤ _
  calc
    _ = (6 * (S.L : ℝ)^6 * Real.exp (ρ * (8 * S.L + 8))) * (Bg * M) := by
      dsimp only [E, F]
      rw [show ρ * (8 * S.L + 8) = ρ * (8 * S.L + 2) + 6 * ρ by ring, Real.exp_add]
      ring
    _ ≤ (4 * (S.L : ℝ)^10 * Real.exp (r * (S.L : ℝ)^4)) * (Bg * M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hPoly (Real.exp_le_exp.mpr hRate)
        (Real.exp_pos _).le (by positivity)) hBase
    _ = _ := by dsimp only [EL]; ring

end

end CoreLean.WalkLocal
