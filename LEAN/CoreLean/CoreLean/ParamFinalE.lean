module

public import CoreLean.LB1
public import CoreLean.NearDerivComp
public import CoreLean.ParamZ
public import CoreLean.ParamFieldN
public import CoreLean.ParamFinalA

@[expose] public section

/-!
# `prop:parameter-field`: the comparisons of the norms at a point, and `(viii)` at the quadruple

* `yNorm_le_blockNorm`: `‖A‖_{y,β} ≤ 2a_j²N_y(A)` (the value terms of `‖·‖_{y,β}` are terms of the first supremum of
  `N_y`, and the local modulus is a part of the modulus of `N_y`);
* `layerNorm_le_sum`: `sup_c ϖ(c₋)a_c‖ν(c)‖ ≤ Σ_{ν(c) ≠ 0} ϖ(c₋)a_c‖ν(c)‖`;
* `opBounds_rate_mono`: (T1), (T3) at a rate `θ` hold at every smaller rate;
* `pf_QT_bound`: `prop:parameter-field`(viii), the bound of `Qᵀ`, at a quadruple admissible on `Y(σ)` for `𝔔_X` with
  `c_cube` below the constant of `eq:average-kernels`, for `ν` vanishing at the bonds whose point of the block of the first
  end does not lie in `Z(σ)` (the averages of the other bonds are formed with the configuration outside the cubes on which
  the quadruple is given).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SmallFieldBlocks Transports
  SFBounds

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- **`‖A‖_{y,β} ≤ 2a_j²N_y(A)`.** -/
theorem yNorm_le_blockNorm (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (A : Forms) (y : Bp S) :
    yNorm U β A y ≤ 2 * (vectorBlockSpacing S y.1 ^ 2 * retainedBlockNorm U β (.field 4) A y) := by
  set a := vectorBlockSpacing S y.1 with ha
  have ha0 : 0 < a := vectorBlockSpacing_pos S y.1
  have hsp : a0 S * aB S y = a := by simp only [ha, aB, vectorBlockSpacing]
  let Df : Fin 4 × Fin 4 → Fine → Mat := fun j => Dfw (a0 S : ℂ) U j.2 (A j.1)
  set s1 := sSup {t | ∃ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1,
    t = (a0 S * aB S y)⁻¹ * ‖fun i => A i x‖ + ‖fun j => Df j x‖} with hs1
  set mN := sSup {t | ∃ j x x' γ, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 ∧
    Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ x ≠ x' ∧ IsShortest x x' γ ∧
    t = ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) (Df j x') - Df j x‖} with hmN
  have hN : retainedBlockNorm U β (.field 4) A y = s1 + mN := rfl
  have hbdd1 : BddAbove {t | ∃ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1,
      t = (a0 S * aB S y)⁻¹ * ‖fun i => A i x‖ + ‖fun j => Df j x‖} := by
    refine (Set.Finite.subset (Set.finite_range fun x : Fine => (a0 S * aB S y)⁻¹ * ‖fun i => A i x‖ +
      ‖fun j => Df j x‖) ?_).bddAbove
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  have hterm : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1,
      a⁻¹ * ‖fun i => A i x‖ + ‖fun j => Df j x‖ ≤ s1 := fun x hx => by
    rw [← hsp]; exact le_csSup hbdd1 ⟨x, hx, rfl⟩
  have hs1n : 0 ≤ s1 := by
    obtain ⟨x, hx⟩ : ∃ x, x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := ⟨y.1, by
      have := mem_blk_bc S y.1
      rwa [SFBounds.bc_of_detB (S := S) y.2] at this⟩
    exact le_trans (add_nonneg (mul_nonneg (inv_nonneg.2 ha0.le) (norm_nonneg _)) (norm_nonneg _)) (hterm x hx)
  have hmN0 : 0 ≤ mN := by
    apply Real.sSup_nonneg
    rintro _ ⟨j, x, x', γ, -, -, -, -, rfl⟩
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) (aB_pos S y).le) _) (norm_nonneg _)
  -- the values on the block
  have hv : sSup {t | ∃ (i : Fin 4) (x : Fine), x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖A i x‖} ≤
      a * s1 := by
    refine Real.sSup_le ?_ (mul_nonneg ha0.le hs1n)
    rintro _ ⟨i, x, hx, rfl⟩
    have h1 := hterm x hx
    have h2 : ‖A i x‖ ≤ ‖fun i => A i x‖ := norm_le_pi_norm (fun i => A i x) i
    have h3 : a⁻¹ * ‖fun i => A i x‖ ≤ s1 := le_trans (le_add_of_nonneg_right (norm_nonneg _)) h1
    calc ‖A i x‖ ≤ ‖fun i => A i x‖ := h2
      _ = a * (a⁻¹ * ‖fun i => A i x‖) := by field_simp
      _ ≤ a * s1 := mul_le_mul_of_nonneg_left h3 ha0.le
  have hd : sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine), x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧
      t = ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖} ≤ s1 := by
    refine Real.sSup_le ?_ hs1n
    rintro _ ⟨i, x, hx, rfl⟩
    have h1 := hterm x hx
    have h2 : ‖Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖ ≤ ‖fun j => Df j x‖ :=
      norm_le_pi_norm (fun j => Df j x) (i.2, i.1)
    have h0 : 0 ≤ a⁻¹ * ‖fun i => A i x‖ := mul_nonneg (inv_nonneg.2 ha0.le) (norm_nonneg _)
    linarith only [h1, h2, h0]
  -- the local modulus is a part of the modulus of `N_y`
  have hm : yMod U β A y ≤ mN := by
    refine Real.sSup_le ?_ hmN0
    rintro _ ⟨i, x, x', γ, hx, hx', hne, -, hγ, rfl⟩
    refine le_csSup (field_modulus_bdd U β Df y) ⟨(i.2, i.1), x, x', γ, ?_, ?_, hne, hγ, ?_⟩
    · rw [Blocks.dinf_comm]; exact hx
    · rw [Blocks.dinf_comm]; exact hx'
    · simp only [aB, Df]
  unfold yNorm
  rw [hN, ← ha]
  have e1 := mul_le_mul_of_nonneg_left hv ha0.le
  have e2 := mul_le_mul_of_nonneg_left hd (sq_nonneg a)
  have e3 := mul_le_mul_of_nonneg_left hm (sq_nonneg a)
  have e4 : a * (a * s1) = a ^ 2 * s1 := by ring
  nlinarith only [e1, e2, e3, e4, hs1n, hmN0, sq_nonneg a]

/-- **The weighted norm of data by the sum over the rows where they do not vanish.** -/
theorem layerNorm_le_sum {Z : Set Torus} {w : Bp S → ℝ} (hw : ∀ y, 0 ≤ w y) (ν : retainedTripleSetRows Z → Mat) :
    retainedTripleSetLayerNorm Z w ν ≤ ∑ c ∈ Finset.univ.filter (fun c => ν c ≠ 0),
      w (layerInitialCenter c.val) * c.val.ac * ‖ν c‖ := by
  have hnn : ∀ c : retainedTripleSetRows Z, 0 ≤ w (layerInitialCenter c.val) * c.val.ac * ‖ν c‖ := fun c =>
    mul_nonneg (mul_nonneg (hw _) (LBond.ac_pos _).le) (norm_nonneg _)
  refine Real.sSup_le ?_ (Finset.sum_nonneg fun c _ => hnn c)
  rintro _ ⟨c, rfl⟩
  have e : retainedAverageLayerWeight S w (-1) c.val * ‖ν c‖ = w (layerInitialCenter c.val) * c.val.ac * ‖ν c‖ := by
    unfold retainedAverageLayerWeight
    rw [neg_neg, Real.rpow_one]
  rw [e]
  by_cases h : ν c = 0
  · rw [h, norm_zero, mul_zero]; exact Finset.sum_nonneg fun c _ => hnn c
  · exact Finset.single_le_sum (f := fun c => w (layerInitialCenter c.val) * c.val.ac * ‖ν c‖)
      (fun c _ => hnn c) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

/-- **(T1), (T3) at a smaller rate.** -/
theorem opBounds_rate_mono [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {Z : Set Torus}
    {V : Config N (SequenceAverages.N0 S)} {op : RetainedTripleSetOperators hG Z} {β B θ θ' : ℝ}
    (h : RetainedTripleSetOperatorBounds hG Z V op β B θ) (hθ : θ' ≤ θ) :
    RetainedTripleSetOperatorBounds hG Z V op β B θ' := by
  have hw : ∀ w : Bp S → ℝ, landauWeightOfRate θ' w → landauWeightOfRate θ w := fun w hw =>
    ⟨hw.1, fun y z => (hw.2 y z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hθ (dB_nonneg S y z))) (hw.1 z).le)⟩
  exact ⟨fun w hw' => h.lift w (hw w hw'), fun w hw' => h.response w (hw w hw')⟩

open BlockFormDirichlet.LayerBump in
/-- **`prop:parameter-field`(viii), the bound of `Qᵀ`, at the quadruple**: at a quadruple admissible on `Y(σ)` for
`𝔔_X` with `c_cube` below the constant `c` of `eq:average-kernels`, for a function `ν` on the bonds of the layers which
vanishes at the bonds whose point of the block of the first end does not lie in `Z(σ)`,
`a(x)³‖(Qᵀν)_i(x)‖ ≤ 48NL³M` if `a_c³‖ν(c)‖ ≤ M` at the bonds `c` whose boxes contain `(x, i)`. -/
theorem pf_QT_bound [NeZero N] {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set Torus}
    (hD : GridDirichlet S hM hR ΩD) {RW : ℕ} {G : GaugeGroup N} {c : ℝ}
    (hc : ∀ (T : SeqDom), hS T = hS S → (∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l) →
      ∀ {j : ℕ} {y : Site (SequenceAverages.N0 T)} {μ : Fin 4}, (j, y, μ) ∈ QB T →
      ∀ {j' : ℕ} {Q : Set (Site (SequenceAverages.N0 T))} {U0 : Config N (SequenceAverages.N0 T)}
        {B : Form1 N (SequenceAverages.N0 T)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → j ≤ j' + 1 →
      RetainedUnit.SmallWith G T j' Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 T),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      (∀ x, dist (T.ef x) (T.ef y) ≤ 2 * sp T.L T.k j → x ∈ Q) → ∀ A : Form1 N (SequenceAverages.N0 T),
      ‖Qat T U A (j, y, μ)‖ ≤ 2 * (((T.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ b ∈ Bq T j y μ, ‖A b.2 b.1‖)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM) (hmM : 2 ≤ S.mM)
    {m n : ℕ} {Yc : Set Torus} {σ : Set Torus} {ccube cE γ β : ℝ} {RX : ℕ} (hcc : ccube ≤ c) {Φ : Quad S N}
    (hΦ : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ) Φ)
    (ν : SequenceIndex.LBond S → Mat)
    (hν : ∀ c' : SequenceIndex.LBond S, ν c' ≠ 0 → S.ef (layerInitialCenter c').1 ∈ ZSigma hD m n Yc σ)
    (i : Fin 4) (x : Fine) {M : ℝ} (hM0 : 0 ≤ M)
    (hMb : ∀ c' : SequenceIndex.LBond S, (x, i) ∈ SFBounds.Bq S c'.scale (initialFine S c') c'.1.2.2 →
      c'.ac ^ 3 * ‖ν c'‖ ≤ M) :
    vectorBlockSpacing S x ^ 3 *
        ‖SequenceAverages.QseqStar S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ν i x‖ ≤
      48 * (N : ℝ) * (S.L : ℝ) ^ 3 * M := by
  have hinj : Function.Injective S.ef := Lattices.emb_injective S.Lpos (SequenceAverages.N0_eq S)
  refine QT_bound hnn hRMn Φ.U ν i x hM0 (fun c' _ hc' A => ?_) hMb
  obtain ⟨q, hq, hY, z, hz, hze⟩ := hν c' hc'
  have hz' : (layerInitialCenter c').1 ∈ enl q 4 := (hinj hze) ▸ hz
  have hq0 := hΦ q 0 hq (Nat.zero_le _) (by simpa using hY)
  have hS1 : Φ ∈ QSmall G ccube 9 q := by
    have h := hq0.1
    simp only [QY, if_true] at h
    exact h.1
  obtain ⟨α, α₁, hα, hα₁, hlt, hcfg⟩ := hS1
  exact hQb_of_small hD hc hnn hq hRM2 hmM hα hα₁ (hlt.le.trans hcc) hcfg c' hz' A

theorem landauFieldNorm_zero' [NeZero N] (V : Config N (SequenceAverages.N0 S)) :
    landauFieldNorm V (fun _ => 1) (0 : Forms) = 0 := by
  have h1 := retainedTripleResponseNorm_field_le V (fun _ => (1 : ℝ)) (fun _ => one_pos) 0 (0 : Forms)
  rw [CoreLean.RetainedVariational.background_triple_zero_norm V _ (fun _ => one_pos) 0] at h1
  exact le_antisymm h1 (landauFieldNorm_nonneg V _ (fun _ => zero_le_one) 0)

theorem layerNorm_zero' (Z : Set Torus) (w : Bp S → ℝ) :
    retainedTripleSetLayerNorm Z w (0 : retainedTripleSetRows Z → Mat) = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (Real.sSup_nonneg ?_)
  · rintro _ ⟨c, rfl⟩; simp
  · rintro _ ⟨c, rfl⟩; simp

theorem layerNorm_nonneg' (Z : Set Torus) (ν : retainedTripleSetRows Z → Mat) :
    0 ≤ retainedTripleSetLayerNorm Z (fun _ => 1) ν := by
  apply Real.sSup_nonneg
  rintro _ ⟨c, rfl⟩
  unfold retainedAverageLayerWeight
  exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (LBond.ac_pos _).le _)) (norm_nonneg _)


end WalkFamilies
end CoreLean
