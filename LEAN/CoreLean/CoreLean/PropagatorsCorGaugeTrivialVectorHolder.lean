module

public import CoreLean.PropagatorsCorGaugeTrivialVectorPointwise
public import CoreLean.PropagatorsCorGaugeTrivialHolder

@[expose] public section

/-! Physical vector cutoff Hölder estimates at a gauge-trivial background. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SFBox SFLocal SequenceAverages SequenceOperators SmallFieldBlocks
  VecUnits RegularAverages Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Site[" T "]" => Site (SequenceAverages.N0 T)
local notation "Forms[" T "]" => Form1 N (SequenceAverages.N0 T)
local notation "oneC" => RelativeAverage.oneC (N := N)
-- Use the same plateau cutoff transfer for the three kinds of vector derivatives.
/-- The vector cutoff Hölder estimates in clause (viii) at a gauge-trivial
background, with separate constants for first and mixed derivatives. -/
theorem retained_vector_holder_of_gauge_trivial (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ αmax r : ℝ, 0 < αmax ∧ 0 < r ∧
      ∀ β₀ : ℝ, 0 ≤ β₀ → β₀ < 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B' : ℝ, 0 ≤ B' ∧
      ∀ S : SeqDom, S.L = R.L → m ≤ S.mM → 21 * R.L ≤ S.R →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)), WideDom S (S.ef ⁻¹' ΩD) →
      ∀ u : Site[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
      ∀ (A : Forms[S]) (α : ℝ), 0 ≤ α → α ≤ αmax →
        (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) ((oneC).gauge u) A α →
        let U₀ := (oneC).gauge u
        let V := AverageHolo.moveC U₀ (truncD S (S.ef ⁻¹' ΩD) A)
        VectorWalkFullHolderClaims S hG ΩD U₀ V β₀ ε B B' r := by
  classical
  have firstOut (b : Bool) := pure_clipped_vector_signed_holder b G hGc hG hconn R.L R.three_le_L
  have firstIn (d : Bool) := pure_clipped_source_signed_holder d G hGc hG hconn R.L R.three_le_L
  have mixed (q : Bool × Bool) :=
    pure_clipped_vector_mixed_holder q.1 q.2 G hGc hG hconn R.L R.three_le_L
  choose mG hmG cG hcG WG WG' TG TG' grad using firstOut
  choose mF hmF cF hcF WF WF' TF TF' source using firstIn
  choose mM hmM cM hcM WM WM' TM TM' cross using mixed
  let maxG := (Finset.univ : Finset Bool).sup mG
  let maxF := (Finset.univ : Finset Bool).sup mF
  let maxM := (Finset.univ : Finset (Bool × Bool)).sup mM
  let m := max maxG (max maxF maxM)
  have leG (b) : mG b ≤ m := (Finset.le_sup (f := mG) (Finset.mem_univ b)).trans (le_max_left _ _)
  have leF (d) : mF d ≤ m := (Finset.le_sup (f := mF) (Finset.mem_univ d)).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have leM (q) : mM q ≤ m := (Finset.le_sup (f := mM) (Finset.mem_univ q)).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  let c := min (min (cG false) (cG true))
    (min (min (cF false) (cF true))
      (min (min (cM (false, false)) (cM (false, true))) (min (cM (true, false)) (cM (true, true)))))
  have hc : 0 < c := lt_min (lt_min (hcG false) (hcG true))
    (lt_min (lt_min (hcF false) (hcF true))
      (lt_min (lt_min (hcM (false, false)) (hcM (false, true)))
        (lt_min (hcM (true, false)) (hcM (true, true)))))
  obtain ⟨⟨hcGf, hcGt⟩, ⟨hcFf, hcFt⟩, ⟨hcMff, hcMft⟩, hcMtf, hcMtt⟩ :
      (c ≤ cG false ∧ c ≤ cG true) ∧ (c ≤ cF false ∧ c ≤ cF true) ∧
      (c ≤ cM (false, false) ∧ c ≤ cM (false, true)) ∧
      c ≤ cM (true, false) ∧ c ≤ cM (true, true) := by
    simpa only [c, le_min_iff] using (le_refl c)
  have leCG (b : Bool) : c ≤ cG b := by cases b <;> assumption
  have leCF (d : Bool) : c ≤ cF d := by cases d <;> assumption
  have leCM (b d : Bool) : c ≤ cM (b, d) := by cases b <;> cases d <;> assumption
  let a := min (c / (R.L : ℝ) ^ 2) (1 / (32 * (R.L : ℝ)))
  let r := (7 / 8 : ℝ) * dsf1 R N
  have hr : 0 < r := mul_pos (by norm_num) (dsf1_pos R N)
  refine ⟨m, (hmG false).trans (leG false), a, r,
    lt_min (div_pos hc (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _)) (by have := CoreLean.SFBox.SeqDomBox.L_pos' R; positivity), hr, ?_⟩
  intro β₀ hβ₀ hβ₀'
  let γ₁ := (β₀ + 1) / 2
  have hγ₁ : 0 < γ₁ := by dsimp [γ₁]; linarith
  have hγ₁' : γ₁ < 1 := by dsimp [γ₁]; linarith
  have hγ₁β : β₀ ≤ γ₁ := by dsimp [γ₁]; linarith
  let cn (T : SeqDom) : ℝ := 864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8
  let CsG (T : SeqDom) (b : Bool) := vectorCoefficient T N c (WG b) (WG' b) (TG b) (TG' b)
  let CsF (T : SeqDom) (d : Bool) := vectorCoefficient T N c (WF d) (WF' d) (TF d) (TF' d)
  let CsM (T : SeqDom) (q : Bool × Bool) := vectorCoefficient T N c (WM q) (WM' q) (TM q) (TM' q)
  let kG (T : SeqDom) (b : Bool) :=
    signedSmallFieldHolderCoeff b T N (dsf1 T N) (CsG T b) (cn T) c γ₁ *
      (16 * (T.L : ℝ) ^ 4 * CsG T b)
  let kF (T : SeqDom) (d : Bool) :=
    Kv T N (dsf1 T N) (CsF T d) (cn T) γ₁ * (16 * (T.L : ℝ) ^ 3 * CsF T d) *
      signedSourceHolderCoefficient d T (dsf1 T N)
  let kM (T : SeqDom) (q : Bool × Bool) (γ : ℝ) :=
    (mixedOutputHolderCoefficient q.1 T c) *
      (Real.sqrt N * K2g T (dsf1 T N) (CsM T q) (cn T) c γ)
  let K := ∑ b : Bool, (|kG R b| + |kF R b|)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hKG (b : Bool) : kG R b ≤ K :=
    (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg (kF R b))).trans
      (Finset.single_le_sum (fun j _ => add_nonneg (abs_nonneg (kG R j)) (abs_nonneg (kF R j)))
        (Finset.mem_univ b)))
  have hKF (d : Bool) : kF R d ≤ K :=
    (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg (kG R d))).trans
      (Finset.single_le_sum (fun j _ => add_nonneg (abs_nonneg (kG R j)) (abs_nonneg (kF R j)))
        (Finset.mem_univ d)))
  let B := 10 * smallFieldCutoffTransferCoefficient R.L r 1 * K
  have hB : 0 ≤ B := by dsimp only [B, smallFieldCutoffTransferCoefficient]; positivity
  refine ⟨B, hB, ?_⟩
  intro ε hε _
  let η := min ε (1 / 2)
  have hη : 0 < η := lt_min hε (by norm_num)
  let I := Set.Icc η (max β₀ (1 / 2))
  have hI : Set.MapsTo (fun γ : ℝ => γ) I (Set.Ioo (0 : ℝ) 1) :=
    fun _ hγ => ⟨hη.trans_le hγ.1, hγ.2.trans_lt (max_lt hβ₀' (by norm_num))⟩
  have hKs : ContinuousOn (Ksfb (cn R)) I := (continuousOn_ksfb (cn R)).mono hI
  have hKsm : ContinuousOn (fun γ : ℝ => Ksfb (cn R) (min γ (1 / 2))) I :=
    (continuousOn_ksfb (cn R)).comp
      (continuous_min.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun γ hγ => ⟨lt_min (hI hγ).1 (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩)
  have hCont (q : Bool × Bool) : ContinuousOn (kM R q) I := by unfold kM K2g; fun_prop
  have hBound (q : Bool × Bool) : ∃ M : ℝ, ∀ γ ∈ I, kM R q γ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact I).bddAbove_image (hCont q)
    exact ⟨M, fun γ hγ => hM ⟨γ, hγ, rfl⟩⟩
  choose Mbound hMbound using hBound
  let W := ∑ q : Bool × Bool, max 0 (Mbound q)
  have hW₀ : 0 ≤ W := Finset.sum_nonneg fun _ _ => le_max_left _ _
  let Q := 2 ^ (16 : ℕ) * (R.L : ℝ) ^ 2 + 4 * (R.L : ℝ) ^ 3 + 16 * c * (R.L : ℝ) ^ 2 + 2
  let Rsrc := max 1 (NW R * Real.exp (r * (16 * (R.L : ℝ) ^ 2 + R.L)) * Q)
  have hRsrc : 0 ≤ Rsrc := zero_le_one.trans (le_max_left _ _)
  let B' := 10 * smallFieldCutoffTransferCoefficient R.L r 0 * (W * Rsrc)
  refine ⟨B', by dsimp only [B', smallFieldCutoffTransferCoefficient]; positivity, ?_⟩
  intro S hSL hm hR ΩD hWide u hu A α hα hSmall hAc hA U V
  let D := S.ef ⁻¹' ΩD
  let X := truncD S D (AdF1 (fun z => (u z)⁻¹) A)
  let V' := (cfgX (truncD S D X)).gauge u
  obtain ⟨hX, hXc, hV⟩ := gauge_trivial_relative_field G hGc hG hconn D u hu A hα hAc hA
  have hV' : V' = V := hV
  have hα' : (S.L : ℝ) ^ 2 * α ≤ c := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos (CoreLean.SFBox.SeqDomBox.L_pos' R) _)).mp (hSmall.trans (min_le_left _ _))
  have hαs : 32 * (S.L : ℝ) * α ≤ 1 := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (by have := CoreLean.SFBox.SeqDomBox.L_pos' R; positivity)).mp (hSmall.trans (min_le_right _ _))
  have hReg : RegFieldOn S D X c := ⟨fun j x i hx h₀ h₁ =>
    (hX.hA j x i hx h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity)),
    fun j x i k hx hx' h₀ h₁ =>
      (hX.hdA j x i k hx hx' h₀ h₁).trans (mul_le_mul_of_nonneg_right hα' (by positivity))⟩
  have hRU : LatticeKappa.IsGField G U := by
    intro i x
    change u x * oneC i x * (u (x + unit _ i))⁻¹ ∈ G.carrier
    simp only [RelativeAverage.oneC, mul_one]
    exact G.carrier.mul_mem (hu x) (G.carrier.inv_mem (hu _))
  have hR8 : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hR8 : 8 ≤ S.R := by have := R.three_le_L; omega
    have hm2 : 2 ≤ S.mM := (hmG false).trans ((leG false).trans hm)
    exact_mod_cast Nat.mul_le_mul hR8 (Nat.pow_le_pow_right S.Lpos hm2)
  have hRate : 7 / 8 * dsf1 S N = r := by simp only [r, dsf1_congr hSL N]
  have hkG (b) : kG S b = kG R b := by
    cases b <;> simp only [kG, CsG, cn, signedSmallFieldHolderCoeff, Bool.false_eq_true, ite_false,
      ite_true, Kh, Khb, C2, Cd, CTh, CF, vectorCoefficient_congr hSL N, dsf1_congr hSL N,
      c1_congr hSL, hSL]
  have hkF (d) : kF S d = kF R d := by
    cases d <;> simp only [kF, CsF, cn, signedSourceHolderCoefficient, Bool.false_eq_true,
      ite_false, ite_true, Kv, Ncb, C2, CTh, CF, vectorCoefficient_congr hSL N,
      dsf1_congr hSL N, c1_congr hSL, hSL]
  have hkM (b d : Bool) (γ : ℝ) : kM S (b, d) γ = kM R (b, d) γ := by
    cases b <;> simp only [kM, CsM, cn, mixedOutputHolderCoefficient, Bool.false_eq_true,
      ite_false, ite_true, K2g, C2, CTh, CF, vectorCoefficient_congr hSL N,
      dsf1_congr hSL N, c1_congr hSL, hSL]
  let P' := GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V' 1 D (PairConcrete.aC_ne S)
  unfold VectorWalkFullHolderClaims
  intro Ω a₀ π Δ F β hβ hβb y p b d i κ ν J M hM hJ hSupp ζ Z₀ Zβ hZ₀ hZβ hζ D₁ Jd E cut
  have hPF : P' = F := congrArg (fun W => GsD S hG (fun _ => True)
    (fun Q => LogM (Q : Mat)) W 1 D (PairConcrete.aC_ne S)) hV'
  have hDiff (s : Bool) (k : Fin 4) :
      vectorSignedDiff s (a₀ : ℂ) V' k = vectorSignedDiff s (a₀ : ℂ) V k := by rw [hV']
  have hkLocal {z : Bp S} {γ : ℝ} {w : Site[S] → ℝ} (hw : BlockHolderCutoff S z γ w 1 4)
      (x x' : Site[S]) (hh : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc z.1) :
      |w x - w x'| ≤ 4 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc z.1) ^ γ := by
    rw [abs_sub_comm]
    exact hw.modulus x x' hh
  let H₀ := 10 * a₀ * K * M
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; have := a0_pos S; positivity
  have hGain (z : Bp S) (k : ℝ) (hk : k ≤ K) :
      a₀ * (4 + 1) * k * aB S z * Real.exp (-(r * dB S z p)) * (2 * M) ≤
        H₀ * aB S z ^ 1 * Real.exp (-(r * dB S z p)) := by
    have ha : 0 ≤ a₀ := (a0_pos S).le
    have hz := (aB_pos S z).le
    calc
      _ = k * (10 * a₀ * M * aB S z * Real.exp (-(r * dB S z p))) := by ring
      _ ≤ K * (10 * a₀ * M * aB S z * Real.exp (-(r * dB S z p))) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by dsimp only [H₀]; rw [pow_one]; ring
  have hOut (z : Bp S) (w : Site[S] → ℝ) (hw : BlockHolderCutoff S z γ₁ w 1 4) :
      holderNorm S.L (S.toDomSeq.sc z.1) U γ₁
          (fun (_ : Unit) x => (w x : ℂ) • D₁ (F J) i x) ≤
        H₀ * aB S z ^ 1 * Real.exp (-(r * dB S z p)) := by
    have raw := grad b S hSL ((leG b).trans hm) hR X c D hWide hReg hc.le (leCG b) hXc u hu
      z p i κ J M hM hSupp hJ w γ₁ 4 1 hγ₁ hγ₁' (by norm_num) (by norm_num)
      hw.supported hw.norm_le (hkLocal hw)
    have key : holderNorm S.L (S.toDomSeq.sc z.1) U γ₁
        (fun (_ : Unit) x => (w x : ℂ) • vectorSignedDiff b (a₀ : ℂ) V' κ (P' J) i x) ≤
          a₀ * (4 + 1) * kG S b * aB S z * Real.exp (-(7 / 8 * dsf1 S N * S.dF z.1 p.1)) *
            (2 * M) := raw
    rw [hPF, hDiff, hkG, hRate] at key
    exact key.trans (hGain z (kG R b) (hKG b))
  have hIn (z : Bp S) (w : Site[S] → ℝ) (hw : BlockHolderCutoff S z γ₁ w 1 4) :
      holderNorm S.L (S.toDomSeq.sc z.1) U γ₁ (fun (_ : Unit) x => (w x : ℂ) • F Jd i x) ≤
        H₀ * aB S z ^ 1 * Real.exp (-(r * dB S z p)) := by
    have raw := source d S hSL ((leF d).trans hm) hR X c D hWide hReg hc.le (leCF d) hXc u hu
      z p i ν J M hM hSupp hJ w γ₁ 4 1 hγ₁ hγ₁' (by norm_num) (by norm_num)
      hw.supported hw.norm_le (hkLocal hw)
    have key : holderNorm S.L (S.toDomSeq.sc z.1) U γ₁
        (fun (_ : Unit) x => (w x : ℂ) • P' (vectorSignedDiff d (a₀ : ℂ) V' ν J) i x) ≤
          a₀ * (4 + 1) * kF S d * aB S z * Real.exp (-(7 / 8 * dsf1 S N * S.dF z.1 p.1)) *
            (2 * M) := raw
    rw [hPF, hDiff, hkF, hRate] at key
    exact key.trans (hGain z (kF R d) (hKF d))
  refine ⟨?_, ?_, ?_⟩
  · have h := gauge_trivial_cutoff_of_stronger_local G hWide hR8 U hRU A hα hαs hA
      y p (D₁ (F J) i) 1 hβ (hβb.trans hγ₁β) hγ₁'.le hH₀ hr.le hOut ζ hZ₀ hZβ hζ
    convert h using 1
    dsimp only [B, H₀, E]
    rw [hSL, pow_one]
    ring
  · have h := gauge_trivial_cutoff_of_stronger_local G hWide hR8 U hRU A hα hαs hA
      y p (F Jd i) 1 hβ (hβb.trans hγ₁β) hγ₁'.le hH₀ hr.le hIn ζ hZ₀ hZβ hζ
    convert h using 1
    dsimp only [B, H₀, E]
    rw [hSL, pow_one]
    ring
  · intro hβε H hH hHolder
    let γ := max β η
    have hγ : 0 < γ := hη.trans_le (le_max_right _ _)
    have hγ₁ : γ < 1 := max_lt (hβb.trans_lt hβ₀') ((min_le_right _ _).trans_lt (by norm_num))
    have hγε : γ ≤ β + ε := max_le (le_add_of_nonneg_right hε.le)
      ((min_le_left _ _).trans (le_add_of_nonneg_left hβ))
    have hγI : γ ∈ I := ⟨le_max_right _ _, max_le_max hβb (min_le_right _ _)⟩
    have hsigned : kM R (b, d) γ ≤ W :=
      (hMbound (b, d) γ hγI).trans ((le_max_right _ _).trans
        (Finset.single_le_sum (fun q _ => le_max_left (0 : ℝ) (Mbound q))
          (Finset.mem_univ (b, d))))
    have hModulus (j z z') (hz : Blocks.d1 z z' ≤ S.L ^ S.toDomSeq.sc p.1) :
        hs (Ad (u z)⁻¹ (J j z) - Ad (u z')⁻¹ (J j z')) ≤
          H * ((Blocks.d1 z z' : ℝ) / aB S p) ^ γ :=
      gauge_trivial_source_modulus G u hu p (J j) hγε hγ hH (hHolder j) z z' (by unfold aB; exact_mod_cast hz)
    have hLw : Lw S c (2 * M) H + 2 * (2 * M) ≤ 2 * (Q * (H + M)) := by
      apply sub_nonneg.mp
      calc
        0 ≤ (2 * (2 ^ (16 : ℕ) * (R.L : ℝ) ^ 2) + 6 * (R.L : ℝ) ^ 3 +
          32 * c * (R.L : ℝ) ^ 2 + 4) * H := by positivity
        _ = _ := by dsimp only [Lw, Q]; rw [hSL]; ring
    have hSourceBound (q) : mixedSourceHolderCoefficient q S (dsf1 S N) c (2 * M) H ≤
        2 * (Rsrc * (H + M)) := by
      cases q
      · simp only [mixedSourceHolderCoefficient, Bool.false_eq_true, ite_false]
        have hh : H + 2 * M ≤ 2 * (H + M) := by linarith
        exact hh.trans (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (add_nonneg hH hM) (le_max_left _ _)) (by norm_num))
      · let factor := NW R * Real.exp (r * (16 * (R.L : ℝ) ^ 2 + R.L))
        have hf : 0 ≤ factor := by dsimp only [factor, NW]; positivity
        have he : NW S * Real.exp (7 / 8 * dsf1 S N * (16 * (S.L : ℝ) ^ 2 + S.L)) =
            factor := by simp only [factor, NW, hSL, hRate]
        have hfQ : factor * Q ≤ Rsrc := le_max_right _ _
        simp only [mixedSourceHolderCoefficient, ite_true, he]
        calc
          factor * (Lw S c (2 * M) H + 2 * (2 * M)) ≤ factor * (2 * (Q * (H + M))) :=
            mul_le_mul_of_nonneg_left hLw hf
          _ = 2 * ((factor * Q) * (H + M)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfQ
            (add_nonneg hH hM)) (by norm_num)
    let H₁ := 10 * (W * Rsrc) * (H + M)
    have hH₁ : 0 ≤ H₁ := by dsimp only [H₁]; positivity
    have hBoth (z : Bp S) (w : Site[S] → ℝ) (hw : BlockHolderCutoff S z γ w 1 4) :
        holderNorm S.L (S.toDomSeq.sc z.1) U γ
          (fun (_ : Unit) x => (w x : ℂ) • D₁ (F Jd) i x) ≤
          H₁ * aB S z ^ 0 * Real.exp (-(r * dB S z p)) := by
      have raw := cross (b,d) S hSL ((leM (b,d)).trans hm) hR X c D hWide hReg hc.le
        (leCM b d) hXc u hu z p i κ ν J M H hM hH hSupp hJ w γ 4 1 hγ hγ₁
        (by norm_num) (by norm_num) hModulus hw.supported hw.norm_le (hkLocal hw)
      have key : holderNorm S.L (S.toDomSeq.sc z.1) U γ
          (fun (_ : Unit) x => (w x : ℂ) • vectorSignedDiff b (a₀ : ℂ) V' κ
            (P' (vectorSignedDiff d (a₀ : ℂ) V' ν J)) i x) ≤
          (4 + 1) * kM S (b, d) γ * Real.exp (-(7 / 8 * dsf1 S N * S.dF z.1 p.1)) *
              mixedSourceHolderCoefficient d S (dsf1 S N) c (2 * M) H := by
        simp only [vectorSignedDiff_apply]
        refine raw.trans_eq ?_
        dsimp only [kM, CsM, cn, vectorCoefficient]
        ring
      simp only [hPF, hDiff, hkM, hRate] at key
      refine key.trans ?_
      have hNonneg : 0 ≤ mixedSourceHolderCoefficient d S (dsf1 S N) c (2 * M) H := by
        cases d
        · simpa only [mixedSourceHolderCoefficient, Bool.false_eq_true, ite_false] using
            add_nonneg hH (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM)
        · simp only [mixedSourceHolderCoefficient, ite_true, Lw, NW]
          positivity
      calc
        _ ≤ (4 + 1) * W * Real.exp (-(r * S.dF z.1 p.1)) * (2 * (Rsrc * (H + M))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsigned (by norm_num)) (Real.exp_pos _).le) (hSourceBound d)
            hNonneg (by positivity)
        _ = _ := by dsimp only [H₁, dB]; rw [pow_zero, mul_one]; ring
    have h := gauge_trivial_cutoff_of_stronger_local G hWide hR8 U hRU A hα hαs hA
      y p (D₁ (F Jd) i) 0 hβ (le_max_left _ _) hγ₁.le hH₁ hr.le hBoth ζ hZ₀ hZβ hζ
    convert h using 1
    dsimp only [B', H₁, E]
    rw [hSL, pow_zero, mul_one]
    ring

end CoreLean.WalkLocal
