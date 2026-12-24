module

public import CoreLean.PropagatorsCorGaugeTrivialHolder

@[expose] public section

/-! Physical block norms for the small-field scalar propagator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SFBox SFLocal SequenceAverages SequenceOperators SmallFieldBlocks
  RegularAverages
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Site[" T "]" => Site (SequenceAverages.N0 T)
local notation "Form[" T "]" => Site[T] → Mat
set_option quotPrecheck false in
local notation "block[" T "," y "]" =>
  Blk (T).toDomSeq ((T).toDomSeq.sc (Subtype.val y)) (Subtype.val y)

private noncomputable def blockCutoff (y : Bp S) (ζ : Site[S] → ℝ) (x : Site[S]) : ℝ :=
  if x ∈ block[S,y] then ζ x else 0

omit [NeZero N] in
private lemma blockCutoff_bound (y : Bp S) (ζ : Site[S] → ℝ) (x : Site[S]) :
    |blockCutoff y ζ x| ≤ ‖ζ‖ := by
  by_cases hx : x ∈ block[S,y]
  · rw [blockCutoff, ite_eq_left hx, ← Real.norm_eq_abs]
    exact norm_le_pi_norm ζ x
  · simp [blockCutoff, hx]

omit [NeZero N] in
private lemma scalarBlockL2_cutoff (y : Bp S) (ζ : Site[S] → ℝ) (f : Form[S]) :
    physicalScalarBlockL2 y (hmulL ζ f) =
      a0 S ^ 2 * Real.sqrt (∑ x, blockCutoff y ζ x ^ 2 * hs2 (f x)) := by
  unfold physicalScalarBlockL2 nrm2
  congr 2
  rw [show block[S,y] = Finset.univ.filter (fun x => x ∈ block[S,y]) by ext x; simp,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ block[S,y]
  · rw [ite_eq_left hx]
    change hs2 ((ζ x : ℂ) • f x) = blockCutoff y ζ x ^ 2 * hs2 (f x)
    rw [hs2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, blockCutoff, ite_eq_left hx]
  · simp [blockCutoff, hx]

omit [NeZero N] in
private lemma scalarBlockL2_supported (p : Bp S) (f : Form[S])
    (hf : ∀ x, x ∉ block[S,p] → f x = 0) :
    physicalScalarBlockL2 p f = a0 S ^ 2 * Real.sqrt (∑ x, hs2 (f x)) := by
  unfold physicalScalarBlockL2 nrm2
  congr 2
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  simp [hf x hx, hs2, ntr]

omit [NeZero N] in
private lemma sqrt_sum_scaled {ι : Type*} [Fintype ι] (a : ℝ) (ha : 0 ≤ a) (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) :
    Real.sqrt (∑ i, (a * Real.sqrt (v i)) ^ 2) = a * Real.sqrt (∑ i, v i) := by
  simp only [mul_pow, Real.sq_sqrt (hv _)]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

omit [NeZero N] in
private lemma scalarFamilyBlockL2_cutoff {ι : Type*} [Fintype ι] (y : Bp S)
    (ζ : Site[S] → ℝ) (f : ι → Form[S]) :
    physicalScalarFamilyBlockL2 y (fun i => hmulL ζ (f i)) =
      a0 S ^ 2 * Real.sqrt (∑ x, blockCutoff y ζ x ^ 2 * ∑ i, hs2 (f i x)) := by
  simp only [physicalScalarFamilyBlockL2, scalarBlockL2_cutoff]
  rw [sqrt_sum_scaled _ (sq_nonneg _) _ (fun i =>
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hs2_nonneg _))]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

omit [NeZero N] in
private lemma scalarFamilyBlockL2_supported {ι : Type*} [Fintype ι] (p : Bp S) (f : ι → Form[S])
    (hf : ∀ i x, x ∉ block[S,p] → f i x = 0) :
    physicalScalarFamilyBlockL2 p f =
      a0 S ^ 2 * Real.sqrt (∑ x, ∑ i, hs2 (f i x)) := by
  simp only [physicalScalarFamilyBlockL2, fun i => scalarBlockL2_supported p (f i) (hf i)]
  rw [sqrt_sum_scaled _ (sq_nonneg _) _ (fun i => Finset.sum_nonneg fun x _ => hs2_nonneg _),
    Finset.sum_comm]

omit [NeZero N] in
private lemma spacing_weight_le (S : SeqDom) (y p : Bp S)
    (hMC : MCond S N) :
    aB S p * Real.exp (-(dsf0 S * dB S y p)) ≤
      (S.L : ℝ) * aB S y * Real.exp (-(dsf0 S / 2 * dB S y p)) := by
  let Rm := ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  have hδ := dsf0_pos S
  have hR : 0 < Rm := by
    dsimp [Rm]
    exact_mod_cast (show 0 < S.R * S.L ^ S.mM from hMC.hR1')
  have hδR := (div_le_iff₀ hδ).mp hMC.hRMs0
  have hratio : Real.log S.L / Rm ≤ dsf0 S / 2 := by
    apply (div_le_iff₀ hR).mpr
    change 32 * Real.log S.L ≤ Rm * dsf0 S at hδR
    nlinarith [mul_pos hR hδ]
  calc
    _ ≤ ((S.L : ℝ) * aB S y *
          Real.exp (Real.log S.L / Rm * dB S y p)) *
          Real.exp (-(dsf0 S * dB S y p)) :=
      mul_le_mul_of_nonneg_right (aB_up S y p) (Real.exp_pos _).le
    _ = (S.L : ℝ) * aB S y *
        Real.exp ((Real.log S.L / Rm - dsf0 S) * dB S y p) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (mul_nonneg (Nat.cast_nonneg _) (aB_pos S y).le)
      have h := mul_le_mul_of_nonneg_right hratio (dB_nonneg S y p)
      linarith
/-- Scalar block estimates for the gauge-trivial branch, in physical units. -/
theorem scalar_propagator_blockL2_of_gauge_trivial (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ αmax r B : ℝ, 0 < αmax ∧ 0 < r ∧ 0 ≤ B ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ αmax →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((RelativeAverage.oneC (N := N)).gauge u) A α →
        let V := AverageHolo.moveC ((RelativeAverage.oneC (N := N)).gauge u)
          (truncD S (S.ef ⁻¹' ΩD) A)
        let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
        ∀ (y p : Bp S) (s t : Bool) (ζ : Site[S] → ℝ),
          let D := physicalScalarDifference S V
          let div := physicalScalarDivergence S V
          let cut := hmulL ζ
          let out (g : Form[S]) := physicalScalarBlockL2 y (cut g)
          let W := B * Real.exp (-(r * dB S y p))
          let b := a0 S * aB S y
          (∀ f : Form[S], (∀ z, z ∉ block[S,p] → f z = 0) →
            let E := ‖ζ‖ * physicalScalarBlockL2 p f
            out (F f) ≤ W * (b ^ 2 * E) ∧
            physicalScalarFamilyBlockL2 y (fun κ => cut (D s κ (F f))) ≤ W * (b * E) ∧
            physicalScalarFamilyBlockL2 y (fun q : Fin 4 × Fin 4 =>
              cut (D s q.1 (D t q.2 (F f)))) ≤ W * E) ∧
          (∀ f : Fin 4 → Form[S], (∀ ν z, z ∉ block[S,p] → f ν z = 0) →
            let E := ‖ζ‖ * physicalScalarFamilyBlockL2 p f
            out (F (div t f)) ≤ W * (b * E) ∧
            physicalScalarFamilyBlockL2 y (fun κ => cut (D s κ (F (div t f)))) ≤ W * E) ∧
          (∀ f : Fin 4 → Fin 4 → Form[S], (∀ κ ν z, z ∉ block[S,p] → f κ ν z = 0) →
            out (F (div s (fun κ => div t (f κ)))) ≤
              W * (‖ζ‖ * physicalScalarFamilyBlockL2 p (fun q : Fin 4 × Fin 4 => f q.1 q.2))) := by
  classical
  obtain ⟨mBase, _, cBase, hcBase, hBase⟩ :=
    Gp_l2_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨mBw, _, cBw, hcBw, hBw⟩ :=
    Gp_l2_bw_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨mFw, _, cFw, hcFw, hFw⟩ :=
    Gp_l2_fw_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨mMix, _, cMix, hcMix, hMix⟩ :=
    Gp_l2_fw_bw_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨mSec, _, cSec, hcSec, hSec⟩ :=
    Gp_l2_second_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨mSecBw, _, cSecBw, hcSecBw, hSecBw⟩ :=
    Gp_l2_second_bw_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨mDual, _, cDual, hcDual, hDual⟩ :=
    Gp_l2_dual_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨mDualBf, _, cDualBf, hcDualBf, hDualBf⟩ :=
    Gp_l2_dual_bwfw_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨mDualFb, _, cDualFb, hcDualFb, hDualFb⟩ :=
    Gp_l2_dual_fwbw_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨mDualFf, _, cDualFf, hcDualFf, hDualFf⟩ :=
    Gp_l2_dual_fwfw_sfG G hGc hG (NeZero.pos N) hconn R.L R.three_le_L
  obtain ⟨mM, hmM, hM⟩ := M_choice R.L N
  let m := max mM (max mBase (max mBw (max mFw (max mMix (max mSec (max mSecBw
    (max mDual (max mDualBf (max mDualFb mDualFf)))))))))
  let c := min cBase (min cBw (min cFw (min cMix (min cSec (min cSecBw
    (min cDual (min cDualBf (min cDualFb cDualFf))))))))
  have hc : 0 < c := by
    simp only [c, lt_min_iff]
    exact ⟨hcBase, hcBw, hcFw, hcMix, hcSec, hcSecBw, hcDual, hcDualBf, hcDualFb, hcDualFf⟩
  let δ := dsf0 R
  let k₀ := Csc R N * Real.exp (2 * δ) ^ 2
  let k₁ := Csc R N * Real.exp (2 * δ) * Real.exp (δ * ((R.L : ℝ) + 2))
  let k₂ := K2L R δ (Csc R N) (4 * N * (R.L : ℝ) ^ 4)
  let k₃ := K2Lb R δ (Csc R N) (4 * N * (R.L : ℝ) ^ 4)
  let K : Fin 10 → ℝ := ![(R.L : ℝ) * k₀, 3 * (R.L : ℝ)^2 * k₀, 12 * (R.L : ℝ)^2 * k₀,
    k₀, 32 * k₁, 3 * (R.L : ℝ) * k₀, 12 * (R.L : ℝ) * k₀, 384 * (R.L : ℝ) * k₁, k₂, k₃]
  let B := (∑ i, |K i|) + |96 * (R.L : ℝ) * k₁|
  have hB (i : Fin 10) : K i ≤ B :=
    (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (K j))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hBff : 96 * (R.L : ℝ) * k₁ ≤ B :=
    (le_abs_self _).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => abs_nonneg (K i)))
  have hBnonneg : 0 ≤ B :=
    add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (K i)) (abs_nonneg _)
  refine ⟨m, hmM.trans (le_max_left _ _), c / (R.L : ℝ) ^ 2, δ / 2, B,
    div_pos hc (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _), half_pos (dsf0_pos R), hBnonneg, ?_⟩
  intro S hSL hm hR ΩD hWide u hu A α hα hSmall hAc hA V F y p s t ζ D div cut out W b
  have hm' : mM ≤ S.mM ∧ mBase ≤ S.mM ∧ mBw ≤ S.mM ∧ mFw ≤ S.mM ∧ mMix ≤ S.mM ∧
      mSec ≤ S.mM ∧ mSecBw ≤ S.mM ∧ mDual ≤ S.mM ∧ mDualBf ≤ S.mM ∧ mDualFb ≤ S.mM ∧
      mDualFf ≤ S.mM := by simpa only [m, max_le_iff] using hm
  obtain ⟨hmM, hmBase, hmBw, hmFw, hmMix, hmSec, hmSecBw, hmDual, hmDualBf, hmDualFb, hmDualFf⟩ := hm'
  have hc' : c ≤ cBase ∧ c ≤ cBw ∧ c ≤ cFw ∧ c ≤ cMix ∧ c ≤ cSec ∧ c ≤ cSecBw ∧
      c ≤ cDual ∧ c ≤ cDualBf ∧ c ≤ cDualFb ∧ c ≤ cDualFf := by
    simpa only [c, le_min_iff] using (le_refl c)
  obtain ⟨hcBase', hcBw', hcFw', hcMix', hcSec', hcSecBw', hcDual', hcDualBf', hcDualFb', hcDualFf'⟩ := hc'
  let Ω := S.ef ⁻¹' ΩD
  let v (x : Site[S]) := (u x)⁻¹
  let X := truncD S Ω (AdF1 v A)
  obtain ⟨hX, hXc, hCfg⟩ := gauge_trivial_relative_field G hGc hG hconn Ω u hu A hα hAc hA
  have hα' : (S.L : ℝ) ^ 2 * α ≤ c := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _)).mp hSmall
  have hXr : RegFieldOn S Ω X c := ⟨fun j x i hx h₀ h₁ =>
    (hX.hA j x i hx h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity)),
    fun j x i k hx hx' h₀ h₁ =>
      (hX.hdA j x i k hx hx' h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity))⟩
  have hBase := @hBase S hSL hmBase hR X c Ω hWide.hwide hXr hc.le hcBase' hXc u hu
  have hBw := @hBw S hSL hmBw hR X c Ω hWide.hwide hXr hc.le hcBw' hXc u hu
  have hFw := @hFw S hSL hmFw hR X c Ω hWide.hwide hXr hc.le hcFw' hXc u hu
  have hMix := @hMix S hSL hmMix hR X c Ω hWide.hwide hXr hc.le hcMix' hXc u hu
  have hSec := @hSec S hSL hmSec hR X c Ω hWide.hwide hXr hc.le hcSec' hXc u hu
  have hSecBw := @hSecBw S hSL hmSecBw hR X c Ω hWide.hwide hXr hc.le hcSecBw' hXc u hu
  have hDual := @hDual S hSL hmDual hR X c Ω hWide.hwide hXr hc.le hcDual' hXc u hu
  have hDualBf := @hDualBf S hSL hmDualBf hR X c Ω hWide.hwide hXr hc.le hcDualBf' hXc u hu
  have hDualFb := @hDualFb S hSL hmDualFb hR X c Ω hWide.hwide hXr hc.le hcDualFb' hXc u hu
  have hDualFf := @hDualFf S hSL hmDualFf hR X c Ω hWide.hwide hXr hc.le hcDualFf' hXc u hu
  rw [hCfg] at hBase hBw hFw hMix hSec hSecBw hDual hDualBf hDualFb hDualFf
  have hk₂ : K2L S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) = k₂ := by
    simp only [k₂, δ, K2L, Kdd, K2b, CF, Csc, dsf0_congr hSL, c1_congr hSL, hSL]
  have hk₃ : K2Lb S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) = k₃ := by
    simp only [k₃, δ, K2Lb, KddSh, K2b, CF, Csc, dsf0_congr hSL, c1_congr hSL, hSL]
  let h := blockCutoff y ζ
  have hhs (x : Site[S]) (hx : x ∉ block[S,y]) : h x = 0 := by simp [h, blockCutoff, hx]
  have hh := blockCutoff_bound y ζ
  have hPull₀ (f : Form[S]) (hf : ∀ x, x ∉ block[S,p] → f x = 0) :
      ∀ x, x ∉ block[S,p] → AdF0 v f x = 0 := fun x hx => by simp [AdF0, Ad, hf x hx]
  have hPull₁ (f : Fin 4 → Form[S]) (hf : ∀ i x, x ∉ block[S,p] → f i x = 0) :
      ∀ i x, x ∉ block[S,p] → AdF1 v f i x = 0 := fun i x hx => by simp [AdF1, Ad, hf i x hx]
  let w := Real.exp (-(δ / 2 * dB S y p))
  let w₁ := Real.exp (-(δ * dB S y p))
  let w₂ := Real.exp (-(7 / 8 * δ * dB S y p))
  have hw₁ : w₁ ≤ w := Real.exp_le_exp.mpr (by
    have hd := mul_nonneg (dsf0_pos R).le (dB_nonneg S y p)
    dsimp [w₁, w, δ]
    linarith)
  have hw₂ : w₂ ≤ w := Real.exp_le_exp.mpr (by
    have hd := mul_nonneg (dsf0_pos R).le (dB_nonneg S y p)
    dsimp [w₂, w, δ]
    linarith)
  have hshift : aB S p * w₁ ≤ (R.L : ℝ) * aB S y * w := by
    simpa only [w₁, w, δ, dsf0_congr hSL, hSL] using spacing_weight_le S y p (hM S hSL hmM hR)
  have ha : 0 ≤ a0 S := (a0_pos S).le
  have hby : 0 ≤ aB S y := (aB_pos S y).le
  have hL : 0 ≤ (R.L : ℝ) := Nat.cast_nonneg _
  have hnorm : 0 ≤ ‖ζ‖ := norm_nonneg _
  have hk₀ : 0 ≤ k₀ := by dsimp [k₀, Csc]; positivity
  have hk₁ : 0 ≤ k₁ := by dsimp [k₁, Csc]; positivity
  have finish {O I k q w' : ℝ} (hI : 0 ≤ I) (hq : 0 ≤ q) (hw' : w' ≤ w)
      (hk : k ≤ B) (hkw' : 0 ≤ w') (hRaw : O ≤ k * w' * (q * (‖ζ‖ * I))) :
      a0 S ^ 2 * O ≤ (B * w) * (q * (‖ζ‖ * (a0 S ^ 2 * I))) := by
    have hkw := mul_le_mul hk hw' hkw' hBnonneg
    calc
      _ ≤ a0 S ^ 2 * (k * w' * (q * (‖ζ‖ * I))) :=
        mul_le_mul_of_nonneg_left hRaw (sq_nonneg _)
      _ = k * w' * (q * (‖ζ‖ * (a0 S ^ 2 * I))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hkw (by positivity)
  have shift {O I k q : ℝ} (hI : 0 ≤ I) (hk : 0 ≤ k) (hq : 0 ≤ q)
      (hRaw : O ≤ k * (aB S p * w₁) * (q * (‖ζ‖ * I))) :
      O ≤ ((R.L : ℝ) * k) * w * ((q * aB S y) * (‖ζ‖ * I)) := by
    calc
      _ ≤ k * ((R.L : ℝ) * aB S y * w) * (q * (‖ζ‖ * I)) :=
        hRaw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift hk) (by positivity))
      _ = _ := by ring
  have hArg₀ (f : Form[S]) :
      AdF0 u (AdF0 v f) = f := AdF0_inv u f
  have hArg₁ (f : Fin 4 → Form[S]) :
      AdF1 u (AdF1 v f) = f := AdF1_inv u f
  have hCut₀ (g : Form[S]) : out g =
      a0 S ^ 2 * Real.sqrt (∑ x, h x ^ 2 * hs2 (g x)) := scalarBlockL2_cutoff y ζ g
  have hCut {ι : Type} [Fintype ι] (g : ι → Form[S]) :
      physicalScalarFamilyBlockL2 y (fun i => cut (g i)) =
        a0 S ^ 2 * Real.sqrt (∑ x, h x ^ 2 * ∑ i, hs2 (g i x)) := scalarFamilyBlockL2_cutoff y ζ g
  have hCs : Csc S N = Csc R N := by simp only [Csc, hSL]
  have second {O I k : ℝ} (hI : 0 ≤ I) (hk : k ≤ B) (hRaw : O ≤ ‖ζ‖ * (k * w₂ * I)) :
      a0 S ^ 2 * O ≤ W * (‖ζ‖ * (a0 S ^ 2 * I)) := by
    have h' : O ≤ k * w₂ * (1 * (‖ζ‖ * I)) := by convert hRaw using 1 <;> ring
    simpa only [one_mul] using finish hI zero_le_one hw₂ hk (Real.exp_pos _).le h'
  refine ⟨?_, ?_, ?_⟩
  · intro f hf E
    have base := @hBase y.1 p.1 y.2 p.2 h ‖ζ‖ hnorm hhs hh (AdF0 v f) (hPull₀ f hf)
      0 (fun _ _ _ => rfl)
    have backward := @hBw y.1 p.1 y.2 p.2 h ‖ζ‖ hnorm hhs hh (AdF0 v f) (hPull₀ f hf)
      0 (fun _ _ _ => rfl)
    have sec := @hSec y.1 p.1 y.2 p.2 h ‖ζ‖ hnorm hhs hh (AdF0 v f) (hPull₀ f hf)
    have secBw := @hSecBw y.1 p.1 y.2 p.2 h ‖ζ‖ hnorm hhs hh (AdF0 v f) (hPull₀ f hf)
    simp only [hArg₀, hCs, dsf0_congr hSL, hSL] at base backward
    rw [hk₂] at sec
    rw [hk₃] at secBw
    simp only [hArg₀, dsf0_congr hSL] at sec secBw
    let I := Real.sqrt (∑ x, hs2 (f x))
    have hI : 0 ≤ I := Real.sqrt_nonneg _
    dsimp only [E]
    rw [scalarBlockL2_supported p f hf]
    refine ⟨?_, ?_, ?_⟩
    · rw [hCut₀]
      have hRaw : Real.sqrt (∑ x, h x ^ 2 * hs2 (F f x)) ≤
          k₀ * (aB S p * w₁) * ((a0 S ^ 2 * aB S y) * (‖ζ‖ * I)) := by
        convert base.1 using 1 <;> dsimp [k₀, w₁, δ, I, dB, aB] <;> (try simp only [hSL]) <;> ring
      have h' := shift hI hk₀ (mul_nonneg (sq_nonneg _) hby) hRaw
      have h'' := finish hI (mul_nonneg (mul_nonneg (sq_nonneg _) hby) hby)
        le_rfl (show (R.L : ℝ) * k₀ ≤ B from hB 0) (Real.exp_pos _).le h'
      convert h'' using 1 <;> dsimp [I, b, W, w] <;> ring
    · rw [hCut]
      cases s
      all_goals simp only [D, physicalScalarDifference_apply, Bool.false_eq_true, ite_false, ite_true]
      · have hRaw : Real.sqrt (∑ x, h x ^ 2 * ∑ i, hs2 (Dbw (a0 S : ℂ) V i (F f) x)) ≤
            (12 * (R.L : ℝ) * k₀) * (aB S p * w₁) * (a0 S * (‖ζ‖ * I)) := by
          convert backward.1 using 1 <;> dsimp [k₀, w₁, δ, I, dB, aB] <;> (try simp only [hSL]) <;> ring
        have h' := shift hI (mul_nonneg (mul_nonneg (by norm_num) hL) hk₀) ha hRaw
        have h'' := finish hI (mul_nonneg ha hby) le_rfl
          (show 12 * (R.L : ℝ)^2 * k₀ ≤ B from hB 2) (Real.exp_pos _).le (by
            convert h' using 1 <;> ring)
        exact h''
      · have hRaw : Real.sqrt (∑ x, h x ^ 2 * ∑ i, hs2 (Dfw (a0 S : ℂ) V i (F f) x)) ≤
            (3 * (R.L : ℝ) * k₀) * (aB S p * w₁) * (a0 S * (‖ζ‖ * I)) := by
          convert base.2.1 using 1 <;> dsimp [k₀, w₁, δ, I, dB, aB] <;> (try simp only [hSL]) <;> ring
        have h' := shift hI (mul_nonneg (mul_nonneg (by norm_num) hL) hk₀) ha hRaw
        exact finish hI (mul_nonneg ha hby) le_rfl
          (show 3 * (R.L : ℝ)^2 * k₀ ≤ B from hB 1) (Real.exp_pos _).le (by
            convert h' using 1 <;> ring)
    · rw [hCut]
      simp only [Fintype.sum_prod_type]
      cases s <;> cases t
      all_goals simp only [D, physicalScalarDifference_apply, Bool.false_eq_true, ite_false, ite_true]
      · exact second hI (show k₃ ≤ B from hB 9) secBw.2.2
      · exact second hI (show k₃ ≤ B from hB 9) secBw.1
      · exact second hI (show k₃ ≤ B from hB 9) secBw.2.1
      · exact second hI (show k₂ ≤ B from hB 8) sec
  · intro f hf E
    have base := @hBase y.1 p.1 y.2 p.2 h ‖ζ‖ hnorm hhs hh 0 (fun _ _ => rfl)
      (AdF1 v f) (hPull₁ f hf)
    have backward := @hBw y.1 p.1 y.2 p.2 h ‖ζ‖ hnorm hhs hh 0 (fun _ _ => rfl)
      (AdF1 v f) (hPull₁ f hf)
    have forward := @hFw y.1 p.1 y.2 p.2 h ‖ζ‖ hnorm hhs hh (AdF1 v f) (hPull₁ f hf)
    have mixed := @hMix y.1 p.1 y.2 p.2 h ‖ζ‖ hnorm hhs hh (AdF1 v f) (hPull₁ f hf)
    simp only [hArg₁, hCs, dsf0_congr hSL, hSL] at base backward forward mixed
    let I := Real.sqrt (∑ x, ∑ i, hs2 (f i x))
    have hI : 0 ≤ I := Real.sqrt_nonneg _
    dsimp only [E]
    rw [scalarFamilyBlockL2_supported p f hf]
    cases t
    · simp only [div, physicalScalarDivergence_backward]
      refine ⟨?_, ?_⟩
      · rw [hCut₀]
        refine finish hI (mul_nonneg ha hby) hw₁ (hB 3) (Real.exp_pos _).le ?_
        convert base.2.2.1 using 1 <;> dsimp [K, k₀, w₁, δ, I, b, dB, aB] <;> (try simp only [hSL]) <;> ring
      · rw [hCut]
        cases s
        all_goals simp only [D, physicalScalarDifference_apply, Bool.false_eq_true, ite_false, ite_true]
        · exact (show _ ≤ W * (1 * (‖ζ‖ * (a0 S ^ 2 * I))) from
            finish hI zero_le_one hw₁ (hB 6) (Real.exp_pos _).le (by
              convert backward.2 using 1 <;> dsimp [K, k₀, w₁, δ, I, dB, aB] <;> (try simp only [hSL]) <;> ring)) |>.trans_eq (by ring)
        · exact (show _ ≤ W * (1 * (‖ζ‖ * (a0 S ^ 2 * I))) from
            finish hI zero_le_one hw₁ (hB 5) (Real.exp_pos _).le (by
              convert base.2.2.2 using 1 <;> dsimp [K, k₀, w₁, δ, I, dB, aB] <;> (try simp only [hSL]) <;> ring)) |>.trans_eq (by ring)
    · simp only [div, physicalScalarDivergence, physicalScalarDifference_apply, ite_true]
      refine ⟨?_, ?_⟩
      · rw [hCut₀]
        refine finish hI (mul_nonneg ha hby) hw₁ (hB 4) (Real.exp_pos _).le ?_
        convert forward.1 using 1 <;> dsimp [K, k₁, w₁, δ, I, b, dB, aB] <;> (try simp only [hSL]) <;> ring
      · rw [hCut]
        cases s
        all_goals simp only [D, physicalScalarDifference_apply, Bool.false_eq_true, ite_false, ite_true]
        · exact (show _ ≤ W * (1 * (‖ζ‖ * (a0 S ^ 2 * I))) from
            finish hI zero_le_one hw₁ (hB 7) (Real.exp_pos _).le (by
              convert mixed using 1 <;> dsimp [K, k₁, w₁, δ, I, dB, aB] <;> (try simp only [hSL]) <;> ring)) |>.trans_eq (by ring)
        · exact (show _ ≤ W * (1 * (‖ζ‖ * (a0 S ^ 2 * I))) from
            finish hI zero_le_one hw₁ hBff (Real.exp_pos _).le (by
              convert forward.2 using 1 <;> dsimp [k₁, w₁, δ, I, dB, aB] <;> (try simp only [hSL]) <;> ring)) |>.trans_eq (by ring)
  · intro f hf
    have pulled (i : Fin 4) := hPull₁ (f i) (hf i)
    have dual := @hDual y.1 p.1 y.2 p.2 h ‖ζ‖ hnorm hhs hh (fun i => AdF1 v (f i)) pulled
    have dualBf := @hDualBf y.1 p.1 y.2 p.2 h ‖ζ‖ hnorm hhs hh (fun i => AdF1 v (f i)) pulled
    have dualFb := @hDualFb y.1 p.1 y.2 p.2 h ‖ζ‖ hnorm hhs hh (fun i => AdF1 v (f i)) pulled
    have dualFf := @hDualFf y.1 p.1 y.2 p.2 h ‖ζ‖ hnorm hhs hh (fun i => AdF1 v (f i)) pulled
    rw [hk₂] at dual
    rw [hk₃] at dualBf dualFb dualFf
    simp only [hArg₁, dsf0_congr hSL] at dual dualBf dualFb dualFf
    rw [hCut₀, scalarFamilyBlockL2_supported p (fun q : Fin 4 × Fin 4 => f q.1 q.2)
      (fun q => hf q.1 q.2)]
    simp only [Fintype.sum_prod_type]
    have hI : 0 ≤ Real.sqrt (∑ x, ∑ i, ∑ j, hs2 (f i j x)) := Real.sqrt_nonneg _
    have hdiv : div s (fun κ => div t (f κ)) =
        ∑ κ, ∑ ν, D s κ (D t ν (f κ ν)) := by
      simp only [div, D, physicalScalarDivergence, map_sum]
    rw [hdiv]
    cases s <;> cases t
    all_goals simp only [D, physicalScalarDifference_apply, Bool.false_eq_true, ite_false, ite_true]
    · exact second hI (show k₂ ≤ B from hB 8) dual
    · exact second hI (show k₃ ≤ B from hB 9) dualBf
    · exact second hI (show k₃ ≤ B from hB 9) dualFb
    · exact second hI (show k₃ ≤ B from hB 9) dualFf

end CoreLean.WalkLocal
