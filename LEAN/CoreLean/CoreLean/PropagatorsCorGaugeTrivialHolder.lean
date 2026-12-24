module

public import CoreLean.PropagatorsCorGaugeTrivialMixed
public import CoreLean.WalkHolderUniformProfile

@[expose] public section

/-! Uniform cutoff Hölder bounds at a gauge-trivial background. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SFLocal SFBox SequenceAverages SequenceOperators SmallFieldBlocks Transports
  LocalLaplacian
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Site[" T "]" => Site (SequenceAverages.N0 T)
local notation "Form[" T "]" => Site[T] → Mat
local notation "oneC" => RelativeAverage.oneC (N := N)

private theorem local_holder_of_global_profile
    (U : Config N (SequenceAverages.N0 S)) (z : Bp S) (f : Form[S]) {β H : ℝ}
    (hβ : 0 ≤ β)
    (h : holderNorm S.L S.k U β (fun (_ : Unit) x => f x) ≤
      (((S.L : ℝ) ^ S.k) / aB S z) ^ β * H) :
    holderNorm S.L (S.toDomSeq.sc z.1) U β (fun (_ : Unit) x => f x) ≤ H := by
  have ha := aB_pos S z
  have hb : 0 < (S.L : ℝ) ^ S.k := pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' S) _
  have he : (aB S z / (S.L : ℝ) ^ S.k) ^ β *
      ((S.L : ℝ) ^ S.k / aB S z) ^ β = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show aB S z / (S.L : ℝ) ^ S.k * ((S.L : ℝ) ^ S.k / aB S z) = 1 from by
        field_simp [ha.ne', hb.ne'], Real.one_rpow]
  calc
    _ ≤ (aB S z / (S.L : ℝ) ^ S.k) ^ β *
          holderNorm S.L S.k U β (fun (_ : Unit) x => f x) :=
      holderNorm_scale_le S.Lpos (S.toDomSeq.sc_le z.1) U hβ _
    _ ≤ (aB S z / (S.L : ℝ) ^ S.k) ^ β * (((S.L : ℝ) ^ S.k / aB S z) ^ β * H) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← mul_assoc, he, one_mul]

private theorem small_field_cutoff_size (S : SeqDom) (y : Bp S) :
    2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S := by
  have hL2 := S.three_le_L
  have hFine : 2 * S.L ^ S.k < SequenceAverages.N0 S := by
    rw [N0_eq]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right (by omega) (by have := S.one_le_mT; omega)) (by norm_num)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.Lpos (S.toDomSeq.sc_le y.1))).trans_lt hFine

/-- The coefficient for transferring a global real-gauge Hölder profile
to the local and global cutoff bounds at a weaker exponent. -/
noncomputable def smallFieldCutoffTransferCoefficient (L : ℕ) (r : ℝ) (s : ℕ) : ℝ :=
  3 * (4 * (L : ℝ) * (1 + 1) + L + 1) * (L : ℝ) ^ (2 * s) *
    Real.exp (2 * r * (8 * (L : ℝ) + 2))

-- Use the real gauge for exponent weakening, then transfer the local norm once.
/-- A stronger-exponent local real-gauge estimate for plateau cutoffs
gives the two cutoff norms for every weaker nonnegative exponent. -/
theorem gauge_trivial_cutoff_of_stronger_local (G : GaugeGroup N)
    {D : Set (Site[S])} (hWide : WideDom S D)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (A : Form1 N (SequenceAverages.N0 S)) {α : ℝ} (hα : 0 ≤ α)
    (hαs : 32 * (S.L : ℝ) * α ≤ 1) (hReg : RegCovFieldOn S (nearD S D) U A α)
    (y p : Bp S) (f : Form[S]) (s : ℕ) {β γ H r : ℝ}
    (hβ : 0 ≤ β) (hβγ : β ≤ γ) (hγ : γ ≤ 1) (hH : 0 ≤ H) (hr : 0 ≤ r)
    (hLocal : ∀ (z : Bp S) (w : Site[S] → ℝ), BlockHolderCutoff S z γ w 1 4 →
      holderNorm S.L (S.toDomSeq.sc z.1) U γ (fun (_ : Unit) x => (w x : ℂ) • f x) ≤
        H * aB S z ^ s * Real.exp (-(r * dB S z p)))
    (ζ : Site[S] → ℝ) {Z₀ Zβ : ℝ} (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) :
    ScalarCutoffHolderBound U (AverageHolo.moveC U (truncD S D A)) y β
      (fun x => (ζ x : ℂ) • f x)
      (smallFieldCutoffTransferCoefficient S.L r s * (Z₀ + Zβ) *
        (H * aB S y ^ s * Real.exp (-(r * dB S y p)))) := by
  let v : Form[S] := fun x => (ζ x : ℂ) • f x
  have hγ₀ := hβ.trans hβγ
  have hβ₁ := hβγ.trans hγ
  have hU' (i x) := G.unitary _ (hU i x)
  have hPath (γ : List (Bond (SequenceAverages.N0 S))) (Z : Mat) :
      ‖Ad (U.hol γ) Z‖ ≤ 1 * ‖Z‖ := by
    rw [one_mul]
    exact (SupportCont.opNorm_Ad_unitary (hol_unitary U hU' γ) Z).le
  let pts : Unit → Finset (Bp S) := fun _ => ∅
  have hHolder (z : Bp S) (d : ℝ) (hd : WalksG.IsLow pts (dB S) [] z p d)
      (w : Site[S] → ℝ) (hw : BlockHolderCutoff S z γ w 1 4) (_ : 1 ≤ S.toDomSeq.sc z.1) :
      holderNorm S.L (S.toDomSeq.sc z.1) U γ (fun (_ : Unit) x => (w x : ℂ) • f x) ≤
        H * aB S z ^ s * Real.exp (-(r * d)) := by
    exact (hLocal z w hw).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hd hr)))
      (mul_nonneg hH (pow_nonneg (aB_pos S z).le _)))
  have hValue (z : Bp S) (d : ℝ) (hd : WalksG.IsLow pts (dB S) [] z p d) :
      nrmB S f z ≤ H * aB S z ^ s * Real.exp (-(r * d)) := by
    obtain ⟨w, hPlateau, hw⟩ := exists_block_holder_plateau S z
    have hw := hw γ hγ
    refine nrmB_le_of (by have := (aB_pos S z).le; positivity) fun x hx => ?_
    have hxNear : (Blocks.dinf x z.1 : ℝ) ≤ 3 / 4 * aB S z := by
      have h₁ := dinf_le_half S hx
      have h₂ := Nat.div_le_self (S.L ^ S.toDomSeq.sc z.1 - 1) 2
      unfold Blocks.half at h₁
      have h₃ : Blocks.dinf x z.1 * 2 ≤ S.L ^ S.toDomSeq.sc z.1 := by
        omega
      have h₄ : (Blocks.dinf x z.1 : ℝ) * 2 ≤ aB S z := by
        unfold aB
        exact_mod_cast h₃
      linarith
    have h := (holderNorm_dominates_sup_on_block z U hγ₀ (small_field_cutoff_size S z)
      (fun x => (w x : ℂ) • f x) (fun x hx => by simp [hw.supported x hx]) x).trans (hLocal z w hw)
    rw [hPlateau x hxNear, Complex.ofReal_one, one_smul] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hd hr)))
      (mul_nonneg hH (pow_nonneg (aB_pos S z).le _)))
  let H' := (4 * (S.L : ℝ) * (1 + 1) + S.L + 1) *
    ((S.L : ℝ) ^ (2 * s) * Real.exp (2 * r * (8 * (S.L : ℝ) + 2))) * (Z₀ + Zβ) *
      (H * aB S y ^ s * Real.exp (-(r * dB S y p)))
  have hH' : 0 ≤ H' := by dsimp only [H']; have := (aB_pos S y).le; positivity
  have hReal : holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => v x) ≤ H' := by
    have h := scalar_walk_holder_of_stronger_exponent S pts [] U y p f s hβ hβγ hγ hH hH
      (by norm_num : 0 ≤ (1 : ℝ)) hr hRM (Dω := dB S y p) le_rfl
      (fun _ z path _ _ _ => hPath path (f z)) hHolder hValue ζ hZ₀ hZβ hζ
    dsimp only at h
    refine h.trans_eq ?_
    dsimp only [H']
    rw [max_self]
    ring
  have hSupp (x : Site[S]) (hx : S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1) : v x = 0 := by
    simp [v, hζ.supported x hx]
  have hRM' : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL := CoreLean.SFBox.SeqDomBox.L_pos' S
    have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    exact (show 3 * (S.L : ℝ) ≤ 8 * (S.L : ℝ) ^ 2 by nlinarith).trans hRM
  have hTransfer := retained_walk_holder_transfer S G hWide hRM' U hU A hα hαs hReg
    (small_field_cutoff_size S) y β hβ hβ₁ v hSupp
  have hSup (x) : ‖v x‖ ≤ H' :=
    (holderNorm_dominates_sup_on_block y U hβ (small_field_cutoff_size S y) v hSupp x).trans hReal
  have hn : ‖v‖ ≤ H' := (pi_norm_le_iff_of_nonneg hH').2 hSup
  have hComplex := hTransfer.1 H' H' hH' hSup hReal
  have hGlobal := (hTransfer.2.2 H' hH' hReal).2
  have he : 3 * H' = smallFieldCutoffTransferCoefficient S.L r s * (Z₀ + Zβ) *
      (H * aB S y ^ s * Real.exp (-(r * dB S y p))) := by
    dsimp only [H', smallFieldCutoffTransferCoefficient]
    ring
  exact ⟨(add_le_add hComplex hn).trans_eq (by rw [← he]; ring),
    hGlobal.trans_eq (congrArg ((a0 S * aB S y) ^ (-β) * ·) he)⟩

/-- A stronger-exponent global real-gauge estimate for plateau cutoffs
gives the two cutoff norms for every weaker nonnegative exponent. -/
theorem gauge_trivial_scalar_cutoff_of_stronger_global (G : GaugeGroup N)
    {D : Set (Site[S])} (hWide : WideDom S D)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (A : Form1 N (SequenceAverages.N0 S)) {α : ℝ} (hα : 0 ≤ α)
    (hαs : 32 * (S.L : ℝ) * α ≤ 1) (hReg : RegCovFieldOn S (nearD S D) U A α)
    (y p : Bp S) (f : Form[S]) (s : ℕ) {β γ H r : ℝ}
    (hβ : 0 ≤ β) (hβγ : β ≤ γ) (hγ : γ ≤ 1) (hH : 0 ≤ H) (hr : 0 ≤ r)
    (hstrong : ∀ (z : Bp S) (w : Site[S] → ℝ), BlockHolderCutoff S z γ w 1 4 →
      holderNorm S.L S.k U γ (fun (_ : Unit) x => (w x : ℂ) • f x) ≤
        (((S.L : ℝ) ^ S.k) / aB S z) ^ γ * (H * aB S z ^ s * Real.exp (-(r * dB S z p))))
    (ζ : Site[S] → ℝ) {Z₀ Zβ : ℝ} (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) :
    ScalarCutoffHolderBound U (AverageHolo.moveC U (truncD S D A)) y β
      (fun x => (ζ x : ℂ) • f x)
      (smallFieldCutoffTransferCoefficient S.L r s * (Z₀ + Zβ) *
        (H * aB S y ^ s * Real.exp (-(r * dB S y p)))) := by
  exact gauge_trivial_cutoff_of_stronger_local G hWide hRM U hU A hα hαs hReg y p f s
    hβ hβγ hγ hH hr (fun z w hw => local_holder_of_global_profile U z _ (hβ.trans hβγ)
      (hstrong z w hw)) ζ hZ₀ hZβ hζ

-- Use one positive exponent throughout the compact coefficient range.
/-- The one-sided scalar cutoff Hölder estimates of (v) in the
gauge-trivial branch, uniform for every exponent from zero to `β₀`. -/
theorem scalar_propagator_first_holder_of_gauge_trivial (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ αmax r : ℝ, 0 < αmax ∧ 0 < r ∧
      ∀ β₀ : ℝ, 0 ≤ β₀ → β₀ < 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ αmax →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        let V := AverageHolo.moveC ((oneC).gauge u) (truncD S (S.ef ⁻¹' ΩD) A)
        let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
        ∀ (y p : Bp S) (β : ℝ), 0 ≤ β → β ≤ β₀ →
        ∀ (ζ : Site[S] → ℝ) (Z₀ Zβ : ℝ), 0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
        ∀ (b : Bool) (κ : Fin 4) (M : ℝ), 0 ≤ M →
        let H := B * (Z₀ + Zβ) * (a0 S * aB S y * Real.exp (-(r * dB S y p)) * M)
        (∀ f : Form[S], (∀ z, ‖f z‖ ≤ M) →
          (∀ z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f z = 0) →
          ScalarCutoffHolderBound ((oneC).gauge u) V y β
            (fun x => (ζ x : ℂ) • physicalScalarDifference S V b κ (F f) x) H) ∧
        (∀ f : Fin 4 → Form[S], (∀ ν z, ‖f ν z‖ ≤ M) →
          (∀ ν z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f ν z = 0) →
          ScalarCutoffHolderBound ((oneC).gauge u) V y β
            (fun x => (ζ x : ℂ) • F (physicalScalarDivergence S V b f) x) H) := by
  have hN := NeZero.pos N
  have hL := R.three_le_L
  obtain ⟨m₁, hm₁, c₁, hc₁, hBw⟩ := Gp_holder_Dbw_sfG G hGc hG hN hconn R.L hL
  obtain ⟨m₂, _, c₂, hc₂, hFw⟩ := Gp_holder_grad_sfG G hGc hG hN hconn R.L hL
  obtain ⟨m₃, _, c₃, hc₃, hDst⟩ := Gp_holder_Dstar_sfG G hGc hG hN hconn R.L hL
  obtain ⟨m₄, _, c₄, hc₄, hDfw⟩ := Gp_holder_fw_sfG G hGc hG hN hconn R.L hL
  let m := max m₁ (max m₂ (max m₃ m₄))
  let c := min c₁ (min c₂ (min c₃ c₄))
  have hc : 0 < c := lt_min hc₁ (lt_min hc₂ (lt_min hc₃ hc₄))
  let αmax := min (c / (R.L : ℝ) ^ 2) (1 / (32 * (R.L : ℝ)))
  let r := (7 / 8 : ℝ) * dsf0 R
  have hr : 0 < r := mul_pos (by norm_num) (dsf0_pos R)
  have hαmax : 0 < αmax := lt_min (div_pos hc (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _)) (by have := CoreLean.SFBox.SeqDomBox.L_pos' R; positivity)
  refine ⟨m, hm₁.trans (le_max_left _ _), αmax, r, hαmax, hr, ?_⟩
  intro β₀ hβ₀ hβ₀'
  let αCN := 4 * N * (R.L : ℝ) ^ 4
  let Cv := 16 * (R.L : ℝ) ^ 3 * Csc R N
  let Cg := 16 * (R.L : ℝ) ^ 4 * Csc R N
  let E := max 1 (2 * Ncb R * Real.exp (r * (8 * (R.L : ℝ) ^ 2 + R.L + 4)))
  let K₁ (γ : ℝ) := Real.sqrt N * Khb R N (dsf0 R) (Csc R N) αCN c γ * Cg
  let K₂ (γ : ℝ) := Real.sqrt N * Kh R N (dsf0 R) (Csc R N) αCN c γ * Cg
  let K₃ (γ : ℝ) := Real.sqrt N * Kv R N (dsf0 R) (Csc R N) αCN γ * Cv
  let I := Set.Icc (1 / 2 : ℝ) (max β₀ (1 / 2))
  have hI : Set.MapsTo (fun γ : ℝ => γ) I (Set.Ioo (0 : ℝ) 1) :=
    fun _ hγ => ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le hγ.1,
      hγ.2.trans_lt (max_lt hβ₀' (by norm_num))⟩
  have hKs : ContinuousOn (Ksfb αCN) I := (continuousOn_ksfb αCN).mono hI
  have hK₁ : ContinuousOn K₁ I := by unfold K₁ Khb; fun_prop
  have hK₂ : ContinuousOn K₂ I := by unfold K₂ Kh; fun_prop
  have hK₃ : ContinuousOn K₃ I := by unfold K₃ Kv; fun_prop
  let K (γ : ℝ) := max (K₁ γ) (max (K₂ γ) (max (K₃ γ) (E * K₃ γ)))
  have hK : ContinuousOn K I := by unfold K; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact I).bddAbove_image hK
  let W := max 0 M
  let C := 5 * smallFieldCutoffTransferCoefficient R.L r 1 * W
  have hW : 0 ≤ W := le_max_left _ _
  have hC : 0 ≤ C := by dsimp only [C, smallFieldCutoffTransferCoefficient]; positivity
  refine ⟨C, hC, ?_⟩
  intro S hSL hm hR ΩD hWide u hu A α hα hSmall hAc hA V F y p β hβ hβb ζ Z₀ Zβ hZ₀ hZβ hζ b κ M₀ hM₀ H
  obtain ⟨hm₁', hm₂', hm₃', hm₄'⟩ :
      m₁ ≤ S.mM ∧ m₂ ≤ S.mM ∧ m₃ ≤ S.mM ∧ m₄ ≤ S.mM := by simpa only [m, max_le_iff] using hm
  let D := S.ef ⁻¹' ΩD
  let X := truncD S D (AdF1 (fun z => (u z)⁻¹) A)
  let a := a0 S
  let U := (oneC).gauge u
  let γ := max β (1 / 2)
  have hγ : 0 < γ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)
  have hγ₁ : γ < 1 := max_lt (hβb.trans_lt hβ₀') (by norm_num)
  have hKγ : K γ ≤ W :=
    (hM ⟨γ, ⟨le_max_right _ _, max_le_max hβb le_rfl⟩, rfl⟩).trans (le_max_right _ _)
  obtain ⟨hX, hXc, hCfg⟩ := gauge_trivial_relative_field G hGc hG hconn D u hu A hα hAc hA
  have hSmall' : α ≤ c / (R.L : ℝ) ^ 2 := hSmall.trans (min_le_left _ _)
  have hα' : (S.L : ℝ) ^ 2 * α ≤ c := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _)).1 hSmall'
  have hXr : RegFieldOn S D X c := ⟨fun j z i hz h₀ h₁ =>
    (hX.hA j z i hz h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity)),
    fun j z i k hz hz' h₀ h₁ =>
      (hX.hdA j z i k hz hz' h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity))⟩
  have hα32 : 32 * (S.L : ℝ) * α ≤ 1 := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (by have := CoreLean.SFBox.SeqDomBox.L_pos' R; positivity)).1 (hSmall.trans (min_le_right _ _))
  have hU : LatticeKappa.IsGField G U := by
    intro i x
    change u x * oneC i x * (u (x + unit _ i))⁻¹ ∈ G.carrier
    simp only [RelativeAverage.oneC, mul_one]
    exact G.carrier.mul_mem (hu x) (G.carrier.inv_mem (hu _))
  have hR8 : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hR8 : 8 ≤ S.R := by omega
    exact_mod_cast Nat.mul_le_mul hR8 (Nat.pow_le_pow_right S.Lpos (hm₁.trans hm₁'))
  let lam (f : Form[S]) := AdF0 (fun x => (u x)⁻¹) f
  have hLam (f : Form[S]) : AdF0 u (lam f) = f := AdF0_inv u f
  have hLm (f : Form[S]) (z) (hf : ‖f z‖ ≤ M₀) : hs (lam f z) ≤ M₀ := by
    refine (hs_le_opNorm hN _).trans ?_
    change ‖Ad (u z)⁻¹ (f z)‖ ≤ M₀
    rw [SupportCont.opNorm_Ad_unitary (G.unitary _ (G.carrier.inv_mem (hu z)))]
    exact hf
  have hL₀ (f : Form[S]) (z) (hf : f z = 0) : lam f z = 0 := by
    change Ad (u z)⁻¹ (f z) = 0
    rw [hf]
    simp [Ad]
  have hrS : 7 / 8 * dsf0 S = r := by rw [dsf0_congr hSL]
  have spec (w : Form[S]) (hp : ∀ z : Bp S, ∀ cut : Site[S] → ℝ, BlockHolderCutoff S z γ cut 1 4 →
      holderNorm S.L S.k U γ (fun (_ : Unit) x => (cut x : ℂ) • w x) ≤
        (((S.L : ℝ) ^ S.k) / aB S z) ^ γ * ((5 * a * W * M₀) * aB S z ^ 1 * Real.exp (-(r * dB S z p)))) :
      ScalarCutoffHolderBound U V y β (fun x => (ζ x : ℂ) • w x) H := by
    have hh := gauge_trivial_scalar_cutoff_of_stronger_global G hWide hR8 U hU A hα hα32 hA y p w 1
      hβ (le_max_left _ _) hγ₁.le (by have := (a0_pos S).le; positivity) hr.le hp ζ hZ₀ hZβ hζ
    convert hh using 1
    dsimp only [smallFieldCutoffTransferCoefficient, H, C, a]
    simp only [pow_one, hSL]
    ring
  have hSupp (z : Bp S) (w : Site[S] → ℝ) (hw : BlockHolderCutoff S z γ w 1 4) :
      ∀ x, aB S z ≤ (Blocks.dinf x z.1 : ℝ) → w x = 0 := by
    intro x hx
    exact hw.supported x (by unfold aB at hx; exact_mod_cast hx)
  have hMod (z : Bp S) (w : Site[S] → ℝ) (hw : BlockHolderCutoff S z γ w 1 4) :
      ∀ x x', (Blocks.d1 x x' : ℝ) ≤ aB S z →
        |w x - w x'| ≤ 4 * ((Blocks.d1 x x' : ℝ) / aB S z) ^ γ := by
    intro x x' hx
    rw [abs_sub_comm]
    exact hw.modulus x x' (by unfold aB at hx; exact_mod_cast hx)
  constructor
  · intro f hf hf₀
    apply spec
    intro z w hw
    let P := (((S.L : ℝ) ^ S.k) / aB S z) ^ γ
    let Wt := P * (5 * a * M₀ * aB S z * Real.exp (-(r * dB S z p)))
    have hWt : 0 ≤ Wt := by
      have := (a0_pos S).le
      have := (aB_pos S z).le
      dsimp only [Wt, P, a]; positivity
    have hF (x) := hLm f x (hf x)
    have hF₀ (x) (hx : aB S p ≤ (Blocks.dinf x p.1 : ℝ)) := hL₀ f x (hf₀ x hx)
    rw [physicalScalarDifference_apply]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      have h := hBw S hSL hm₁' hR X c D hWide.hwide hXr hc.le (min_le_left _ _) hXc u hu
        (y := z.1) p.2 hM₀ hF₀ hF hγ hγ₁ w (by norm_num : (0 : ℝ) ≤ 4)
        (by norm_num : (0 : ℝ) ≤ 1) (hSupp z w hw) hw.norm_le (hMod z w hw) κ
      rw [hCfg, hLam, hrS] at h
      refine h.trans ?_
      calc
        _ = K₁ γ * Wt := by
          dsimp only [K₁, Cg, Wt, P, a, aB, dB, Khb, Cd, Csc, C2, CTh, CF, αCN]
          rw [dsf0_congr hSL]
          simp only [c1_congr hSL, hSL] <;> ring
        _ ≤ W * Wt := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hKγ) hWt
        _ = _ := by dsimp only [Wt, P]; rw [pow_one]; ring
    · simp only [ite_true]
      have h := hFw S hSL hm₂' hR X c D hWide.hwide hXr hc.le
        ((min_le_right _ _).trans (min_le_left _ _)) hXc u hu
        (y := z.1) p.2 hM₀ hF₀ hF hγ hγ₁ w (by norm_num : (0 : ℝ) ≤ 4)
        (by norm_num : (0 : ℝ) ≤ 1) (hSupp z w hw) hw.norm_le (hMod z w hw) κ
      rw [hCfg, hLam, hrS] at h
      refine h.trans ?_
      calc
        _ = K₂ γ * Wt := by
          dsimp only [K₂, Cg, Wt, P, a, aB, dB, Kh, Cd, Csc, C2, CTh, CF, αCN]
          rw [dsf0_congr hSL]
          simp only [c1_congr hSL, hSL] <;> ring
        _ ≤ W * Wt := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans ((le_max_right _ _).trans hKγ)) hWt
        _ = _ := by dsimp only [Wt, P]; rw [pow_one]; ring
  · intro f hf hf₀
    let g := AdF1 (fun x => (u x)⁻¹) f
    have hg : AdF1 u g = f := AdF1_inv u f
    have hG (i x) := hLm (f i) x (hf i x)
    have hG₀ (i x) (hx : aB S p ≤ (Blocks.dinf x p.1 : ℝ)) := hL₀ (f i) x (hf₀ i x hx)
    apply spec
    intro z w hw
    let P := (((S.L : ℝ) ^ S.k) / aB S z) ^ γ
    let Wt := P * (5 * a * M₀ * aB S z * Real.exp (-(r * dB S z p)))
    have hWt : 0 ≤ Wt := by
      have := (a0_pos S).le
      have := (aB_pos S z).le
      dsimp only [Wt, P, a]; positivity
    cases b
    · rw [physicalScalarDivergence_backward]
      have h := hDst S hSL hm₃' hR X c D hWide.hwide hXr hc.le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hXc u hu
        (y := z.1) p.2 (lam := g) hM₀ hG₀ hG hγ hγ₁ w (by norm_num : (0 : ℝ) ≤ 4)
        (by norm_num : (0 : ℝ) ≤ 1) (hSupp z w hw) hw.norm_le (hMod z w hw)
      rw [hCfg, hg, hrS] at h
      refine h.trans ?_
      calc
        _ = K₃ γ * Wt := by
          dsimp only [K₃, Cv, Wt, P, a, aB, dB, Kv, Csc, C2, CTh, CF, αCN]
          rw [dsf0_congr hSL]
          simp only [c1_congr hSL, hSL] <;> ring
        _ ≤ W * Wt := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hKγ))) hWt
        _ = _ := by dsimp only [Wt, P]; rw [pow_one]; ring
    · have hForward : physicalScalarDivergence S V true f =
          ∑ μ, Dfw (a : ℂ) V μ (f μ) := by
        simp only [a, physicalScalarDivergence, physicalScalarDifference_apply, ite_true]
      rw [hForward]
      have h := hDfw S hSL hm₄' hR X c D hWide.hwide hXr hc.le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hXc u hu
        (y := z.1) p.2 (lam := g) hM₀ hG₀ hG hγ hγ₁ w (by norm_num : (0 : ℝ) ≤ 4)
        (by norm_num : (0 : ℝ) ≤ 1) (hSupp z w hw) hw.norm_le (hMod z w hw)
      rw [hCfg, hg, hrS] at h
      have hKn : 0 ≤ K₃ γ := by
        have hL0 := (CoreLean.SFBox.SeqDomBox.L_pos' R).le
        have hCs : 0 ≤ Csc R N := by unfold Csc; positivity
        have hC2 : 0 ≤ C2 R (dsf0 R) (Csc R N) αCN := by
          unfold C2 CTh CF Ksf Summation.ContSeq.c1
          have hCN : 0 ≤ αCN := by dsimp only [αCN]; positivity
          positivity
        have hn : 0 ≤ Ksfb αCN γ := by
          unfold Ksfb KD KH
          have hC := CS_pos hγ hγ₁
          have hC' := CS'_pos hγ₁
          have hCN : 0 ≤ αCN := by dsimp only [αCN]; positivity
          positivity
        have hcv : 0 ≤ CTh R (dsf0 R) (Csc R N) := by
          unfold CTh CF Csc Summation.ContSeq.c1
          positivity
        dsimp only [K₃, Cv, Kv]
        positivity
      refine h.trans ?_
      calc
        _ = (2 * Ncb R * Real.exp (r * (8 * (R.L : ℝ) ^ 2 + R.L + 4))) * (K₃ γ * Wt) := by
          dsimp only [K₃, Cv, Wt, P, a, aB, dB, Kv, Ncb, Csc, C2, CTh, CF, αCN]
          rw [dsf0_congr hSL]
          simp only [c1_congr hSL, hSL] <;> ring
        _ ≤ E * (K₃ γ * Wt) := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hKn hWt)
        _ = (E * K₃ γ) * Wt := by ring
        _ ≤ W * Wt := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hKγ))) hWt
        _ = _ := by dsimp only [Wt, P]; rw [pow_one]; ring

-- The source exponent supplies a positive intermediate exponent even at beta zero.
/-- The mixed cutoff Hölder estimate in (v), with both signs and the
source modulus at `β + ε`, in the gauge-trivial alternative. -/
theorem scalar_propagator_mixed_holder_of_gauge_trivial (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ αmax r : ℝ, 0 < αmax ∧ 0 < r ∧
      ∀ β₀ : ℝ, 0 ≤ β₀ → β₀ < 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ αmax →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        let V := AverageHolo.moveC ((oneC).gauge u) (truncD S (S.ef ⁻¹' ΩD) A)
        let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
        ∀ (y p : Bp S) (β : ℝ), 0 ≤ β → β ≤ β₀ → β + ε ≤ 1 →
        ∀ (ζ : Site[S] → ℝ) (Z₀ Zβ : ℝ), 0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
        ∀ (b d : Bool) (κ : Fin 4) (f : Fin 4 → Form[S]) (M H : ℝ), 0 ≤ M → 0 ≤ H →
          (∀ ν z, ‖f ν z‖ ≤ M) → (∀ ν z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f ν z = 0) →
          (∀ ν, holderNorm S.L (S.toDomSeq.sc p.1) ((oneC).gauge u) (β + ε)
            (fun (_ : Unit) z => f ν z) ≤ H) →
          ScalarCutoffHolderBound ((oneC).gauge u) V y β
            (fun x => (ζ x : ℂ) •
              physicalScalarDifference S V b κ (F (physicalScalarDivergence S V d f)) x)
            (B * (Z₀ + Zβ) * (Real.exp (-(r * dB S y p)) * (H + M))) := by
  have hN := NeZero.pos N
  have hL := R.three_le_L
  obtain ⟨m₁, hm₁, c₁, hc₁, hBB⟩ := Gp_holder_second_bw_sfG G hGc hG hN hconn R.L hL
  obtain ⟨m₂, _, c₂, hc₂, hBF⟩ := Gp_holder_second_bwfw_sfG G hGc hG hN hconn R.L hL
  obtain ⟨m₃, _, c₃, hc₃, hFB⟩ := Gp_holder_second_sfG G hGc hG hN hconn R.L hL
  obtain ⟨m₄, _, c₄, hc₄, hFF⟩ := Gp_holder_second_fw_sfG G hGc hG hN hconn R.L hL
  let m := max m₁ (max m₂ (max m₃ m₄))
  let c := min c₁ (min c₂ (min c₃ c₄))
  have hc : 0 < c := lt_min hc₁ (lt_min hc₂ (lt_min hc₃ hc₄))
  let αmax := min (c / (R.L : ℝ) ^ 2) (1 / (32 * (R.L : ℝ)))
  let r := (7 / 8 : ℝ) * dsf0 R
  have hr : 0 < r := mul_pos (by norm_num) (dsf0_pos R)
  have hαmax : 0 < αmax := lt_min (div_pos hc (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _)) (by have := CoreLean.SFBox.SeqDomBox.L_pos' R; positivity)
  refine ⟨m, hm₁.trans (le_max_left _ _), αmax, r, hαmax, hr, ?_⟩
  intro β₀ hβ₀ hβ₀' ε hε hε₁
  let η := min ε (1 / 2)
  have hη : 0 < η := lt_min hε (by norm_num)
  have hη₁ : η ≤ 1 / 2 := min_le_right _ _
  let I := Set.Icc η (max β₀ (1 / 2))
  let CN := 4 * N * (R.L : ℝ) ^ 4
  let K (γ : ℝ) := (N : ℝ) * K2h R N (dsf0 R) c γ
  have hI : Set.MapsTo (fun γ : ℝ => γ) I (Set.Ioo (0 : ℝ) 1) :=
    fun _ hγ => ⟨hη.trans_le hγ.1, hγ.2.trans_lt (max_lt hβ₀' (by norm_num))⟩
  have hKs : ContinuousOn (Ksfb CN) I := (continuousOn_ksfb CN).mono hI
  have hKsm : ContinuousOn (fun γ : ℝ => Ksfb CN (min γ (1 / 2))) I :=
    (continuousOn_ksfb CN).comp
      (continuous_min.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun γ hγ => ⟨lt_min (hI hγ).1 (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩)
  have hK : ContinuousOn K I := by unfold K K2h; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact I).bddAbove_image hK
  let W := max 0 M
  let E₁ := max 1 (2 + 8 * c * (R.L : ℝ) ^ 2)
  let E₂ := NW R * Real.exp (r * (16 * (R.L : ℝ) ^ 2 + R.L))
  let Q := 2 ^ (16 : ℕ) * (R.L : ℝ) ^ 2 + 4 * (R.L : ℝ) ^ 3 + 16 * c * (R.L : ℝ) ^ 2 + 2
  let E₃ := max 1 (E₂ * Q)
  let C := 5 * smallFieldCutoffTransferCoefficient R.L r 0 * (E₁ * E₃ * W)
  have hW : 0 ≤ W := le_max_left _ _
  have h₁ : 0 ≤ E₁ := zero_le_one.trans (le_max_left _ _)
  have h₂ : 0 ≤ E₂ := by dsimp only [E₂, NW]; positivity
  have h₃ : 0 ≤ E₃ := zero_le_one.trans (le_max_left _ _)
  have hQn : 0 ≤ Q := by dsimp only [Q]; positivity
  have hC : 0 ≤ C := by dsimp only [C, smallFieldCutoffTransferCoefficient]; positivity
  refine ⟨C, hC, ?_⟩
  intro S hSL hm hR ΩD hWide u hu A α hα hSmall hAc hA V F y p β hβ hβb hβε ζ Z₀ Zβ
    hZ₀ hZβ hζ b d κ f M₀ H hM₀ hH hf hSupp hHolder
  obtain ⟨hm₁', hm₂', hm₃', hm₄'⟩ :
      m₁ ≤ S.mM ∧ m₂ ≤ S.mM ∧ m₃ ≤ S.mM ∧ m₄ ≤ S.mM := by simpa only [m, max_le_iff] using hm
  let D := S.ef ⁻¹' ΩD
  let X := truncD S D (AdF1 (fun z => (u z)⁻¹) A)
  let g := AdF1 (fun z => (u z)⁻¹) f
  let U := (oneC).gauge u
  let γ := max β η
  have hγ : 0 < γ := hη.trans_le (le_max_right _ _)
  have hγ₁ : γ < 1 := max_lt (hβb.trans_lt hβ₀') (hη₁.trans_lt (by norm_num))
  have hγε : γ ≤ β + ε := max_le (le_add_of_nonneg_right hε.le)
    ((min_le_left _ _).trans (le_add_of_nonneg_left hβ))
  have hKγ : K γ ≤ W :=
    (hM ⟨γ, ⟨le_max_right _ _, max_le_max hβb hη₁⟩, rfl⟩).trans (le_max_right _ _)
  obtain ⟨hX, hXc, hCfg⟩ := gauge_trivial_relative_field G hGc hG hconn D u hu A hα hAc hA
  have hSmall' : α ≤ c / (R.L : ℝ) ^ 2 := hSmall.trans (min_le_left _ _)
  have hα' : (S.L : ℝ) ^ 2 * α ≤ c := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _)).1 hSmall'
  have hXr : RegFieldOn S D X c := ⟨fun j z i hz h₀ h₁ =>
    (hX.hA j z i hz h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity)),
    fun j z i k hz hz' h₀ h₁ =>
      (hX.hdA j z i k hz hz' h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity))⟩
  have hα32 : 32 * (S.L : ℝ) * α ≤ 1 := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (by have := CoreLean.SFBox.SeqDomBox.L_pos' R; positivity)).1 (hSmall.trans (min_le_right _ _))
  have hU : LatticeKappa.IsGField G U := by
    intro i x
    change u x * oneC i x * (u (x + unit _ i))⁻¹ ∈ G.carrier
    simp only [RelativeAverage.oneC, mul_one]
    exact G.carrier.mul_mem (hu x) (G.carrier.inv_mem (hu _))
  have hR8 : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hR8 : 8 ≤ S.R := by omega
    exact_mod_cast Nat.mul_le_mul hR8 (Nat.pow_le_pow_right S.Lpos (hm₁.trans hm₁'))
  have hInv : AdF1 u g = f := AdF1_inv u f
  have hg₀ (i z) (hz : aB S p ≤ (Blocks.dinf z p.1 : ℝ)) : g i z = 0 := by
    change Ad (u z)⁻¹ (f i z) = 0
    rw [hSupp i z hz]
    simp [Ad]
  have hgM (i z) : hs (g i z) ≤ M₀ := by
    refine (hs_le_opNorm hN _).trans ?_
    change ‖Ad (u z)⁻¹ (f i z)‖ ≤ M₀
    rw [SupportCont.opNorm_Ad_unitary (G.unitary _ (G.carrier.inv_mem (hu z)))]
    exact hf i z
  have hgH (i z z') (hzz' : (Blocks.d1 z z' : ℝ) ≤ aB S p) :
      hs (g i z - g i z') ≤ H * ((Blocks.d1 z z' : ℝ) / aB S p) ^ γ :=
    gauge_trivial_source_modulus G u hu p (f i) hγε hγ hH (hHolder i) z z' hzz'
  have hLw : Lw S c M₀ H + 2 * M₀ ≤ Q * (H + M₀) := by
    dsimp only [Lw, Q]
    rw [hSL]
    apply sub_nonneg.mp
    calc
      0 ≤ (2 ^ (16 : ℕ) * (R.L : ℝ) ^ 2 + 2 * (R.L : ℝ) ^ 3 + 16 * c * (R.L : ℝ) ^ 2 + 2) * H :=
        mul_nonneg (by positivity) hH
      _ = _ := by ring
  have hForward : physicalScalarDivergence S V true f = ∑ μ, Dfw (a0 S : ℂ) V μ (f μ) := by
    simp only [physicalScalarDivergence, physicalScalarDifference_apply, ite_true]
  let v := physicalScalarDifference S V b κ (F (physicalScalarDivergence S V d f))
  let C₀ := 5 * (E₁ * E₃ * W) * (H + M₀)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hfinal := gauge_trivial_scalar_cutoff_of_stronger_global G hWide hR8 U hU A hα
    hα32 hA y p v 0 hβ (le_max_left _ _) hγ₁.le hC₀ hr.le ?_ ζ hZ₀ hZβ hζ
  · convert hfinal using 1
    dsimp only [C, C₀]
    rw [pow_zero, mul_one, hSL]
    ring
  · intro z w hw
    let P := (((S.L : ℝ) ^ S.k) / aB S z) ^ γ
    let E := Real.exp (-(r * dB S z p))
    let Z := P * (5 * E)
    have hZ : 0 ≤ Z := by
      have := (aB_pos S z).le
      dsimp only [Z, P]
      positivity
    have hrS : 7 / 8 * dsf0 S = r := by rw [dsf0_congr hSL]
    have hSupp₀ : ∀ x, aB S z ≤ (Blocks.dinf x z.1 : ℝ) → w x = 0 := by
      intro x hx
      exact hw.supported x (by unfold aB at hx; exact_mod_cast hx)
    have hMod : ∀ x x', (Blocks.d1 x x' : ℝ) ≤ aB S z →
        |w x - w x'| ≤ 4 * ((Blocks.d1 x x' : ℝ) / aB S z) ^ γ := by
      intro x x' hx
      rw [abs_sub_comm]
      exact hw.modulus x x' (by unfold aB at hx; exact_mod_cast hx)
    have rescale (b' e' Q' A' : ℝ) (hb : 0 ≤ b') (he : 0 ≤ e') (hb' : b' ≤ E₁)
        (hq : 0 ≤ Q') (hEq : e' * Q' ≤ E₃) (hA' : 0 ≤ A') (hQ' : A' ≤ Q' * (H + M₀)) :
        b' * e' * K γ * Z * A' ≤ P * (C₀ * aB S z ^ 0 * E) := by
      calc
        _ ≤ b' * e' * W * Z * A' := by gcongr
        _ ≤ (b' * e' * W * Z) * (Q' * (H + M₀)) :=
          mul_le_mul_of_nonneg_left hQ' (by positivity)
        _ = b' * (e' * Q') * (W * Z * (H + M₀)) := by ring
        _ ≤ E₁ * E₃ * (W * Z * (H + M₀)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hb' hEq (mul_nonneg he hq) h₁) (by positivity)
        _ = _ := by dsimp only [Z, C₀]; rw [pow_zero, mul_one]; ring
    have hB : 2 + 8 * c * (R.L : ℝ) ^ 2 ≤ E₁ := le_max_right _ _
    have hb : 0 ≤ 2 + 8 * c * (R.L : ℝ) ^ 2 := by positivity
    have h1B : 1 ≤ E₁ := le_max_left _ _
    have hE3 : E₂ * Q ≤ E₃ := le_max_right _ _
    have h1E : 1 * (1 : ℝ) ≤ E₃ := by rw [one_mul]; exact le_max_left _ _
    have hLw₀ : 0 ≤ Lw S c M₀ H + 2 * M₀ := by unfold Lw; positivity
    -- the constants at `S` are those at `R`, which has the same lattice ratio
    have hNW : NW S = NW R := by unfold NW; rw [hSL]
    have hK2 : K2h S N (dsf0 S) c γ = K2h R N (dsf0 R) c γ := by
      rw [dsf0_congr hSL]
      simp only [K2h, Csc, C2, CTh, CF, c1_congr hSL, hSL]
    dsimp only [v]
    rw [physicalScalarDifference_apply]
    cases b <;> cases d
    · simp only [Bool.false_eq_true, ite_false, physicalScalarDivergence_backward]
      have h := hBB S hSL hm₁' hR X c D hWide.hwide hXr hc.le (min_le_left _ _) hXc u hu
        (y := z.1) p.2 (lam := g) hM₀ hH hγ hγ₁ hg₀ hgM hgH w (by norm_num : (0 : ℝ) ≤ 4)
        (by norm_num : (0 : ℝ) ≤ 1) hSupp₀ hw.norm_le hMod κ
      rw [hCfg, hInv, hrS] at h
      refine h.trans ?_
      calc
        _ = (2 + 8 * c * (R.L : ℝ) ^ 2) * 1 * K γ * Z * (H + M₀) := by
          dsimp only [K, Z, P, E, aB, dB]
          simp only [hK2, hSL]
          ring
        _ ≤ _ := rescale (2 + 8 * c * (R.L : ℝ) ^ 2) 1 1 (H + M₀) hb zero_le_one hB zero_le_one h1E (add_nonneg hH hM₀)
          (by rw [one_mul])
    · simp only [Bool.false_eq_true, ite_false, hForward]
      have h := hBF S hSL hm₂' hR X c D hWide.hwide hXr hc.le
        ((min_le_right _ _).trans (min_le_left _ _)) hXc u hu
        (y := z.1) p.2 (lam := g) hM₀ hH hγ hγ₁ hg₀ hgM hgH w (by norm_num : (0 : ℝ) ≤ 4)
        (by norm_num : (0 : ℝ) ≤ 1) hSupp₀ hw.norm_le hMod κ
      rw [hCfg, hInv, hrS] at h
      refine h.trans ?_
      calc
        _ = (2 + 8 * c * (R.L : ℝ) ^ 2) * E₂ * K γ * Z * (Lw S c M₀ H + 2 * M₀) := by
          dsimp only [K, E₂, Z, P, E, aB, dB]
          simp only [hK2, hNW, hSL]
          ring
        _ ≤ _ := rescale (2 + 8 * c * (R.L : ℝ) ^ 2) E₂ Q (Lw S c M₀ H + 2 * M₀) hb h₂ hB hQn hE3 hLw₀ hLw
    · simp only [ite_true, physicalScalarDivergence_backward]
      have h := hFB S hSL hm₃' hR X c D hWide.hwide hXr hc.le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hXc u hu
        (y := z.1) p.2 (lam := g) hM₀ hH hγ hγ₁ hg₀ hgM hgH w (by norm_num : (0 : ℝ) ≤ 4)
        (by norm_num : (0 : ℝ) ≤ 1) hSupp₀ hw.norm_le hMod κ
      rw [hCfg, hInv, hrS] at h
      refine h.trans ?_
      calc
        _ = 1 * 1 * K γ * Z * (H + M₀) := by
          dsimp only [K, Z, P, E, aB, dB]
          simp only [hK2, hSL]
          ring
        _ ≤ _ := rescale 1 1 1 (H + M₀) zero_le_one zero_le_one h1B zero_le_one h1E
          (add_nonneg hH hM₀) (by rw [one_mul])
    · simp only [ite_true, hForward]
      have h := hFF S hSL hm₄' hR X c D hWide.hwide hXr hc.le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hXc u hu
        (y := z.1) p.2 (lam := g) hM₀ hH hγ hγ₁ hg₀ hgM hgH w (by norm_num : (0 : ℝ) ≤ 4)
        (by norm_num : (0 : ℝ) ≤ 1) hSupp₀ hw.norm_le hMod κ
      rw [hCfg, hInv, hrS] at h
      refine h.trans ?_
      calc
        _ = 1 * E₂ * K γ * Z * (Lw S c M₀ H + 2 * M₀) := by
          dsimp only [K, E₂, Z, P, E, aB, dB]
          simp only [hK2, hNW, hSL]
          ring
        _ ≤ _ := rescale 1 E₂ Q (Lw S c M₀ H + 2 * M₀) zero_le_one h₂ h1B hQn hE3 hLw₀ hLw

end CoreLean.WalkLocal
