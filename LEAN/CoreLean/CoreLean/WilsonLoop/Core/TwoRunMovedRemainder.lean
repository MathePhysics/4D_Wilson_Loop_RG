module

public import CoreLean.HolderNorm
public import CoreLean.RelativeAverageBackground
public import CoreLean.WilsonLoop.Core.AverageTranslation
public import CoreLean.WilsonLoop.Core.AxialSmallnessBetweenOp
public import CoreLean.WilsonLoop.Core.ComplexAverageUnitary
public import CoreLean.WilsonLoop.Core.CurlAverage
public import CoreLean.WilsonLoop.Core.HessianTranslation
public import CoreLean.WilsonLoop.Core.TwoRunMovedAverage
public import CoreLean.WilsonLoop.GaugeGroup.AdUnitary

/-!
# Differences of the remainder of a moved average

## Main statements

* `Crem_translate` and `Crem_congr` give translation and locality of the box function.
* `RelativeAverage.exists_norm_Crem_sub_Crem_le`: the remainder is Lipschitz in the field, with a
  constant proportional to the size of the fields.
* `Transports.holderNorm_le_two_mul` bounds the Hölder seminorm by the supremum.
* `exists_norm_grad_firstRemainder_le` gives the local covariant difference estimate.
* `exists_holder1_firstRemainder_le` gives the scaled global estimate.

## Implementation notes

Transport the translated box back along straight segments. The ladder estimate controls
the change of background by the plaquettes between the boxes, including when the two
directions coincide. Apply Cauchy's estimate in the background and the mean value
inequality in the field, then compare the straight transport with the average.

In Supplement `def:two-run-step`(iv), take `a = a₋₁`, `t = aₙ = L^(n+1) a` and
`ω = α (a/t)²`. The plaquette hypothesis `ω ≤ c (La/t)` then asks for `α ≤ c L^(n+2)`.
Along the chain, `lem:regular-real-points`(i) gives `α = (3/2) L⁻² αᵣ`, so one can
choose `αᵣ` sufficiently small after fixing `L`.

Both the local and the global estimates retain the factor `L⁻²` from the proof of
`lem:moved-average`(iii). The printed `L²` in the first bound is a slip.

## References

Supplement `lem:moved-average`(iii), `eq:moved-average-field` and `def:two-run-step`(iv).
Core `prop:relative-average`(vi), `prop:relative-average-order`(iii),(v) and `eq:scaled-norms`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open RelativeAverage BlockPaths LatticePaths AxialReference AverageHolo RegularAverages
  BlockHolonomies RetainedUnit WilsonLoop LatticeKappa Transports StraightExtension Metric

variable {N n h m k : ℕ} [NeZero n]

local notation "L₁" h:arg => (2 * h + 1 : ℕ)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "box₁" h:arg y:arg μ:arg => boxR y (loD h) (hiD h μ μ)

namespace RelativeAverage

open MultiscaleAverages

/-- The box function of Supplement `eq:moved-average-field` commutes with translation. -/
theorem Crem_translate (U : Config N n) (B : Form1 N n) (t y : Site n) (μ : Fin 4) (h : ℕ) :
    Crem (translate U t) (translateForm t B) (y + t) μ h = Crem U B y μ h := by
  rw [Crem, relLog_translate, Qlin_translate, Crem]

/-- Locality of the remainder in both variables, Core `prop:relative-average`(i). -/
theorem Crem_congr (hn : 4 * h + 2 ≤ n) {U V : Config N n} {A B : Form1 N n}
    {y : Site n} {μ : Fin 4} (hU : ∀ i z, BoxBond y h μ i z → U i z = V i z)
    (hA : ∀ i z, BoxBond y h μ i z → A i z = B i z) :
    Crem U A y μ h = Crem V B y μ h := by
  rw [Crem, relLog_congr hn hU hA, Qlin_congr hn hU hA, Crem]

open Classical in
/-- **The remainder of the average is Lipschitz with a small constant** (Core
`prop:relative-average`(vi), the bound of the derivative of `C(U; ·)`), at one bond:
`‖C(U; B) - C(U; B')‖ ≤ C b ‖B - B'‖` with the norm of `B - B'` on the box of the bond, if `B` and
`B'` are at most `b ≤ c` there. -/
theorem exists_norm_Crem_sub_Crem_le [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 4 ≤ n →
      ∀ (U : Config N n), U.IsGaugeField → ∀ (y : Site n) (μ : Fin 4),
      PlaqBoundHS U (boxR y (loD h) (hiD h μ μ)) c →
      ∀ (B B' : Form1 N n) {b : ℝ}, 0 ≤ b → b ≤ c →
      (∀ κ z, BoxBond y h μ κ z → ‖B κ z‖ ≤ b) → (∀ κ z, BoxBond y h μ κ z → ‖B' κ z‖ ≤ b) →
        ‖Crem U B y μ h - Crem U B' y μ h‖ ≤ C * b * ‖restrictF (B - B') (InBoxB y h μ)‖ := by
  obtain ⟨_, C, -, hC, H⟩ := MultiscaleAverages.exists_zeroBackgroundAt G hG h
  have hr := MultiscaleAverages.movedAverageRadius_pos G hG h
  refine ⟨MultiscaleAverages.movedAverageRadius G hG h / 2, C, by positivity, hC, ?_⟩
  intro n _ hn U hU y μ hP B B' b hb hbc hB hB'
  -- The remainder reads the restriction of the form to the box.
  have hres (A : Form1 N n) : Crem U (restrictF A (InBoxB y h μ)) y μ h = Crem U A y μ h :=
    Crem_congr (by omega) (fun _ _ _ ↦ rfl) fun _ _ hz ↦ restrictF_box_apply _ hz
  have hZ (Z : Form1 N n) (hZ : Z ∈ Metric.closedBall 0 b) :=
    H U hU hn y μ (hP.mono subset_rfl (by linarith)) Z ((norm_restrictF_le _ _).trans_lt
      ((mem_closedBall_zero_iff.1 hZ).trans_lt (by linarith)))
  have hdiff (Z) (h' : Z ∈ Metric.closedBall 0 b) :
      DifferentiableAt ℂ (fun W ↦ Crem U W y μ h) Z :=
    (hZ Z h').diff.sub ((Qlin U y μ h).differentiableAt.const_smul ((2 * h + 1 : ℕ) : ℂ))
  have hder (Z) (h' : Z ∈ Metric.closedBall 0 b) :
      ‖fderiv ℂ (fun W ↦ Crem U W y μ h) Z‖ ≤ C * b := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W ↦
      ((hZ Z h').deriv_le W).trans ?_
    have := (norm_restrictF_le Z (InBoxB y h μ)).trans (mem_closedBall_zero_iff.1 h')
    have := norm_restrictF_le W (InBoxB y h μ)
    gcongr
  have hmvt := (convex_closedBall (0 : Form1 N n) b).norm_image_sub_le_of_norm_fderiv_le hdiff hder
    (mem_closedBall_zero_iff.2 (norm_restrictF_box_le hb hB'))
    (mem_closedBall_zero_iff.2 (norm_restrictF_box_le hb hB))
  have hsub : restrictF B (InBoxB y h μ) - restrictF B' (InBoxB y h μ) =
      restrictF (B - B') (InBoxB y h μ) := (map_sub (restrictBoxL y h μ) B B').symm
  simpa only [hres, hsub] using hmvt

/-- Core `prop:relative-average`(ii), with the input restricted after changing gauge. -/
private theorem exists_Crem_gauge (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 4 ≤ n →
      ∀ (V : Config N n), V.IsGaugeField → ∀ (y : Site n) (μ : Fin 4),
      PlaqBoundHS V (box₁ h y μ) c → ∀ u : Site n → Matˣ, (∀ z, IsU (u z)) →
      ∀ D E : Form1 N n, (∀ i z, BoxBond y h μ i z → ‖D i z‖ ≤ c) →
      (∀ i z, BoxBond y h μ i z → E i z = Ad (u z) (D i z)) →
      Crem (V.gauge u) E y μ h = Ad (u y) (Crem V D y μ h) := by
  classical
  choose a ha hlog using fun μ ↦ relLog_cov_core (N := N) h μ
  choose b hb hlin using fun μ ↦ cov_core (N := N) h μ
  let c := Finset.univ.inf' Finset.univ_nonempty (fun μ ↦ min (a μ / 2) (b μ))
  have hc : 0 < c := (Finset.lt_inf'_iff _).mpr fun μ _ ↦
    lt_min (half_pos (ha μ)) (hb μ)
  refine ⟨c, hc, ?_⟩
  intro n _ hn V hV y μ hP u hu D E hD hE
  have hmin : c ≤ min (a μ / 2) (b μ) := Finset.inf'_le _ (Finset.mem_univ μ)
  have h₁ := (hmin.trans (min_le_left _ _)).trans_lt (half_lt_self (ha μ))
  have h₂ := hmin.trans (min_le_right _ _)
  have hz : ∀ i z, BoxBond y h μ i z → ‖(0 : Form1 N n) i z‖ ≤ c :=
    fun _ _ _ ↦ by simpa using hc.le
  have hl := hlog μ V hV hn y c c hc.le hc.le h₁.le h₁.le hP 0 hz u hu D E hE
    ((norm_restrictF_box_le hc.le hD).trans_lt h₁)
  have hq := hlin μ V hV hn y c c hc.le hc.le h₂ h₂ hP 0 hz u hu D E hE
  rw [moveC_zero] at hl hq
  rw [Crem, hl, hq, Crem, Ad_sub, Ad_smul]

/-- Core `prop:relative-average-order`(v) for one step, with a perturbation
of the background measured as a multiplicative error on box bonds. -/
private theorem exists_Crem_background (h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 4 ≤ n →
      ∀ (U V : Config N n), U.IsGaugeField →
      ∀ (y : Site n) (μ : Fin 4) (q : ℝ), 0 ≤ q → q ≤ 1 →
      PlaqBoundHS U (box₁ h y μ) c →
      (∀ i z, BoxBond y h μ i z → ‖((V i z * (U i z)⁻¹ : Matˣ) : Mat) - 1‖ ≤ c * q) →
      ∀ B : Form1 N n, ‖B‖ ≤ c →
      ‖Crem V B y μ h - Crem U B y μ h‖ ≤ C * q * ‖B‖ ^ 2 := by
  classical
  choose a ha hh using fun μ ↦ Q_C_background_holo (N := N) h μ
  obtain ⟨r, _, _, C, _, hr, -, -, hC, -, H⟩ := relative_average_box_uniform (N := N) h
  let R := min 1 (min r (Finset.univ.inf' Finset.univ_nonempty a))
  have hR : 0 < R := lt_min one_pos (lt_min hr ((Finset.lt_inf'_iff _).mpr fun i _ ↦ ha i))
  have hr' : R ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨R / 4, C, by positivity, hC, ?_⟩
  intro n _ hn U V hU y μ q hq hq₁ hP hV B hB
  have hR' : R ≤ a μ := (min_le_right _ _).trans
    ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ μ)))
  have hB' : ‖B‖ < R := hB.trans_lt (by linarith)
  have hd := (hh μ U hU hn y (R / 4) (by positivity) (by linarith) hP).2 B
    (hB'.trans_le hR')
  have M (A : Form1 N n) (hA : A ∈ ball 0 R) :
      ‖Crem (moveC U A) B y μ h‖ ≤ C * ‖B‖ ^ 2 := by
    have hA' := (mem_ball_zero_iff.mp hA).le.trans hr'
    have hbox := H μ U hU hn y (R / 4) ‖A‖ (by positivity) (norm_nonneg _) (by linarith)
      hA' hP A (boxBond_le_norm A) B
    have hBr := norm_restrictF_le B (InBoxB y h μ)
    exact (hbox.2.2 (hBr.trans_lt (hB'.trans_le hr'))).1.trans (by gcongr)
  let W : Config N n := fun i z ↦ V i z * (U i z)⁻¹
  let A := restrictF (fun i z ↦ Apos W i z) (InBoxB y h μ)
  have hw (i z) (hz : BoxBond y h μ i z) :=
    eq_expU_Apos_and_norm_le (W := W) (ρ := i) (z := z) (hV i z hz)
      (by have : R ≤ 1 := min_le_left _ _; nlinarith)
  have hA : ‖A‖ ≤ 2 * (R / 4 * q) :=
    norm_restrictF_box_le (by positivity) fun i z hz ↦ (hw i z hz).2
  have he : Crem V B y μ h = Crem (moveC U A) B y μ h := by
    refine Crem_congr (by omega) (fun i z hz ↦ ?_) fun _ _ _ ↦ rfl
    rw [moveC, show A i z = Apos W i z from restrictF_box_apply _ hz, ← (hw i z hz).1]
    exact (inv_mul_cancel_right _ _).symm
  have hl := lip_half_ball hR (hd.mono (ball_subset_ball hR')) M
    (x := A) (y := 0) (by nlinarith) (by rw [norm_zero]; positivity)
  rw [moveC_zero, sub_zero] at hl
  rw [he]
  refine hl.trans ((mul_le_mul_of_nonneg_left hA (by positivity)).trans_eq ?_)
  field_simp
  ring

/-- One step of Core `prop:relative-average-order`(iii),(v). Compare in a unitary
gauge. The size of the field is `b`, the relative change of the field is at most `q`,
and both the background change and the plaquettes are at most `c q`. -/
private theorem exists_Crem_comparison [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 4 ≤ n →
      ∀ (U V : Config N n), U.IsGaugeField → V.IsGaugeField →
      ∀ (y : Site n) (μ : Fin 4) (q b : ℝ), 0 ≤ q → q ≤ 1 → 0 ≤ b → b ≤ c →
      PlaqBoundHS U (box₁ h y μ) (c * q) → PlaqBoundHS V (box₁ h y μ) (c * q) →
      ∀ u : Site n → Matˣ, (∀ z, IsU (u z)) →
      (∀ i z, BoxBond y h μ i z →
        ‖((V.gauge u i z * (U i z)⁻¹ : Matˣ) : Mat) - 1‖ ≤ c * q) →
      ∀ B D : Form1 N n, (∀ i z, BoxBond y h μ i z → ‖B i z‖ ≤ b) →
      (∀ i z, BoxBond y h μ i z → ‖D i z‖ ≤ b) →
      (∀ i z, BoxBond y h μ i z → ‖Ad (u z) (D i z) - B i z‖ ≤ q * b) →
      ‖Crem U B y μ h‖ ≤ C * b ^ 2 ∧ ‖Crem V D y μ h‖ ≤ C * b ^ 2 ∧
      ‖Ad (u y) (Crem V D y μ h) - Crem U B y μ h‖ ≤ C * q * b ^ 2 := by
  classical
  obtain ⟨r, hr, hgauge⟩ := exists_Crem_gauge (N := N) h
  obtain ⟨s, K, hs, hK, hbg⟩ := exists_Crem_background (N := N) h
  obtain ⟨C₂, _, h₂, -, H⟩ := exists_zeroBackgroundAt G hG h
  obtain ⟨t, C₃, ht, h₃, hlip⟩ := exists_norm_Crem_sub_Crem_le G hG h
  have hR := movedAverageRadius_pos G hG h
  let c := min (min r s) (min t (movedAverageRadius G hG h / 2))
  have hc : 0 < c := by unfold c; positivity
  have cr : c ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have cs : c ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have ct : c ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have cR : c < movedAverageRadius G hG h :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hR)
  refine ⟨c, C₂ + (K + C₃), hc, by positivity, ?_⟩
  intro n _ hn U V hU hV y μ q b hq hq₁ hb hbc hP hP' u hu hW B D hB hD hΔ
  have hqc := mul_le_of_le_one_right hc.le hq₁
  have hnorm (T : Config N n) (hT : T.IsGaugeField) (hp : PlaqBoundHS T (box₁ h y μ) (c * q))
      (A : Form1 N n) (ha : ∀ i z, BoxBond y h μ i z → ‖A i z‖ ≤ b) :
      ‖Crem T A y μ h‖ ≤ (C₂ + (K + C₃)) * b ^ 2 := by
    have ht := norm_restrictF_box_le hb ha
    refine (H T hT hn y μ (hp.mono Set.Subset.rfl (hqc.trans cR.le)) A
      (ht.trans_lt (hbc.trans_lt cR))).norm_le.trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨hnorm U hU hP B hB, hnorm V hV hP' D hD, ?_⟩
  -- Restrict both fields to the original box, the second one after the change of gauge.
  let E := restrictBoxL y h μ (AdF u D)
  let F := restrictBoxL y h μ B
  have hE : ‖E‖ ≤ b := norm_restrictF_box_le hb fun i z hz ↦ by
    change ‖Ad (u z) (D i z)‖ ≤ b
    rw [SupportCont.opNorm_Ad_unitary (hu z)]
    exact hD i z hz
  have hF : ‖F‖ ≤ b := norm_restrictF_box_le hb hB
  have hEF : ‖E - F‖ ≤ q * b := by
    rw [show E - F = restrictBoxL y h μ (AdF u D - B) from (map_sub _ _ _).symm]
    exact norm_restrictF_box_le (by positivity) hΔ
  have he := hgauge hn V hV y μ (hP'.mono Set.Subset.rfl (hqc.trans cr)) u hu D E
    (fun i z hz ↦ (hD i z hz).trans (hbc.trans cr)) fun i z hz ↦ restrictF_box_apply _ hz
  have hf : Crem U F y μ h = Crem U B y μ h :=
    Crem_congr (by omega) (fun _ _ _ ↦ rfl) fun _ _ hz ↦ restrictF_box_apply _ hz
  -- Change the background at fixed E, then change the field at fixed U.
  have h₁ := hbg hn U (V.gauge u) hU y μ q hq hq₁ (hP.mono Set.Subset.rfl (hqc.trans cs))
    (fun i z hz ↦ (hW i z hz).trans (mul_le_mul_of_nonneg_right cs hq)) E (hE.trans (hbc.trans cs))
  have h₂' := (hlip hn U hU y μ (hP.mono Set.Subset.rfl (hqc.trans ct)) E F hb (hbc.trans ct)
    (fun i z hz ↦ (boxBond_le_norm E i z hz).trans hE)
    fun i z hz ↦ (boxBond_le_norm F i z hz).trans hF).trans
      (mul_le_mul_of_nonneg_left ((norm_restrictF_le _ _).trans hEF) (by positivity))
  rw [← he, ← hf]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Crem U E y μ h) _).trans
    ((add_le_add h₁ h₂').trans ?_)
  calc
    _ ≤ K * q * b ^ 2 + C₃ * b * (q * b) := by gcongr
    _ ≤ (C₂ + (K + C₃)) * q * b ^ 2 := by nlinarith only [show 0 ≤ C₂ * q * b ^ 2 by positivity]

end RelativeAverage

/-- The discrete estimate of Supplement `lem:moved-average`(iii) for any finite family.
Distinct sites are at least one lattice step apart. -/
theorem Transports.holderNorm_le_two_mul {ι : Type*} [Fintype ι] {U : Config N n}
    (hU : U.IsGaugeField) {l : ℕ} (hl : 0 < l) (j : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (f : ι → Site n → Mat) :
    holderNorm l j U β f ≤ 2 * ((l : ℝ) ^ j) ^ β * ‖f‖ := by
  refine (holderNorm_le_iff (by positivity)).mpr ?_
  intro i x x' γ hne _ _
  have hd : (1 : ℝ) ≤ Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hne
  have hw : ((Blocks.d1 x x' : ℝ) / (l : ℝ) ^ j) ^ (-β) ≤ ((l : ℝ) ^ j) ^ β := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    exact Real.rpow_le_rpow (by positivity) (div_le_self (by positivity) hd) hβ
  have hs (z) : ‖f i z‖ ≤ ‖f‖ := (norm_le_pi_norm _ _).trans (norm_le_pi_norm f i)
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ?_
  rw [SupportCont.opNorm_Ad_unitary (hol_isU hU _)]
  exact (mul_le_mul hw (add_le_add (hs _) (hs _)) (by positivity) (by positivity)).trans_eq
    (by ring)

omit [NeZero n] in
/-- Operator norm version of the plaquette bound in Supplement `lem:curl-average`. -/
theorem BlockHolonomies.PlaqBoundHS.plaqBound {U : Config N n} {R : Set (Site n)}
    {ω : ℝ} (hp : PlaqBoundHS U R ω) : PlaqBound U R (Real.sqrt N * ω) := by
  exact fun i j z _ hz ↦ (opNorm_le_sqrt_mul_hs _).trans
    (mul_le_mul_of_nonneg_left (hp i j z hz) (Real.sqrt_nonneg _))

namespace MultiscaleAverages

local notation "boxes" h:arg y:arg μ:arg ν:arg =>
  Set.union (box₁ h y μ) (box₁ h (cPlus y ν h) μ)

/-- Every intermediate translate lies in the two boxes of Supplement `lem:moved-average`. -/
private theorem mem_boxes {y z : Site n} {μ : Fin 4} (ν : Fin 4) (hz : z ∈ box₁ h y μ)
    {j : ℕ} (hj : j ≤ L₁ h) :
    z + j • unit n ν ∈ boxes h y μ ν := by
  obtain ⟨v, hv, rfl⟩ := hz
  have hvν := hv ν
  by_cases e : v ν + j ≤ hiD h μ μ ν
  · left
    refine ⟨v + Pi.single ν (j : ℤ), fun σ ↦ ?_, by rw [ofs_add_single, natCast_zsmul]⟩
    by_cases hs : σ = ν
    · subst σ
      simp only [Pi.add_apply, Pi.single_eq_same]
      omega
    simpa [hs] using hv σ
  · right
    refine ⟨v + Pi.single ν ((j : ℤ) - ↑(L₁ h)), fun σ ↦ ?_, ?_⟩
    · by_cases hs : σ = ν
      · subst σ
        simp only [Pi.add_apply, Pi.single_eq_same, loD, hiD] at hvν e ⊢
        split_ifs at * <;> omega
      simpa [hs] using hv σ
    · rw [ofs_add_single, cPlus_eq, ofs_add_base, sub_smul, natCast_zsmul, natCast_zsmul]
      abel

/-- Summing the forward differences along a segment in Supplement `lem:moved-average`(iii). -/
private theorem norm_seg_sub {U : Config N n} (hU : U.IsGaugeField) (ν : Fin 4)
    (f : Form0 N n) (z : Site n) {d : ℝ} (l : ℕ)
    (hd : ∀ j < l, ‖Ad (U ν (z + j • unit n ν)) (f (z + j • unit n ν + unit n ν)) -
      f (z + j • unit n ν)‖ ≤ d) :
    ‖Ad (U.hol (seg ν true z l)) (f (z + l • unit n ν)) - f z‖ ≤ l * d := by
  induction l with
  | zero => simp [seg, Config.hol, Ad_one]
  | succ l ih =>
    rw [seg_succ_end, hol_append_single, Ad_mul, succ_nsmul, ← add_assoc]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (Ad (U.hol (seg ν true z l)) (f (z + l • unit n ν))) _).trans ?_
    rw [← Ad_sub, SupportCont.opNorm_Ad_unitary (hol_isU hU _)]
    exact (add_le_add (hd l (by omega)) (ih fun j hj ↦ hd j (by omega))).trans_eq
      (by push_cast; ring)

/-- The change of background in Supplement `lem:moved-average`(iii), by a ladder
between each bond and its translate. -/
private theorem norm_gauge_translate_le {U : Config N n} (hU : U.IsGaugeField)
    {R : Set (Site n)} {δ : ℝ} (hδ : 0 ≤ δ) (hP : PlaqBound U R δ)
    (ν i : Fin 4) (z : Site n) (l : ℕ)
    (hz : ∀ j ≤ l, z + j • unit n ν ∈ R ∧ z + unit n i + j • unit n ν ∈ R) :
    ‖(((translate U (-(l • unit n ν))).gauge (fun x ↦ U.hol (seg ν true x l)) i z *
      (U i z)⁻¹ : Matˣ) : Mat) - 1‖ ≤ l * δ := by
  have hl : ∀ j < l, LadderIn R (dvec ν true)
      ([(⟨z, i, true⟩ : Bond n)].map (Bond.shift · (j • dvec ν true))) := by
    intro j hj t ht
    simp only [List.map_singleton, List.mem_singleton] at ht
    subst t
    have he := hz (j + 1) hj
    rw [succ_nsmul, ← add_assoc, ← add_assoc] at he
    simp only [Bond.shift, Bond.plus, dvec, ↓reduceIte]
    rw [add_right_comm z (j • unit n ν)]
    exact ⟨(hz j hj.le).1, (hz j hj.le).2, he.1, he.2⟩
  have H := iterated_ladder hU hδ hP ν true l [⟨z, i, true⟩] z ⟨rfl, trivial⟩ hl
  simpa only [Config.gauge, translate, sub_neg_eq_add, List.map_singleton, Bond.shift,
    LatticePaths.hol_cons, hol_nil, mul_one, Config.val, ↓reduceIte, endpt, Bond.plus,
    dvec, List.length_singleton, Nat.cast_one, mul_inv_rev, mul_assoc] using H

open Filter Topology in
/-- The transport term of Supplement `lem:moved-average`(iii). Choose the curvature
threshold also small enough for the ladder estimate with target `d q`. -/
private theorem exists_transport_threshold [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) (h : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ c ≤ d ∧ ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      L₁ h * (Real.sqrt N * (c * q)) ≤ d * q ∧
      ∀ {n : ℕ} [NeZero n], 4 * h + 4 ≤ n → ∀ (U : Config N n), IsGField G U →
      ∀ (y : Site n) (μ ν : Fin 4), PlaqBoundHS U (boxes h y μ ν) (c * q) →
      IsU (avgM U y ν h) ∧
      ‖(avgM U y ν h : Mat) - U.hol (seg ν true y (L₁ h))‖ ≤ Real.pi / 2 * q := by
  obtain ⟨r, hr⟩ := GaugeGroup.exists_isLogRadius_of_isClosed hG
  let K : ℝ := 4 * (L₁ h : ℝ) * h + 6 * (h : ℝ) ^ 2
  have ev : ∀ᶠ c in 𝓝[>] (0 : ℝ), c ≤ d ∧ L₁ h * (Real.sqrt N * c) ≤ d ∧
      Real.sqrt N * (4 * (2 * h + 1) ^ 2 * c) < 1 ∧ K * (Real.sqrt N * c) ≤ r := by
    apply eventually_nhdsWithin_of_eventually_nhds
    refine (eventually_le_nhds hd).and (Eventually.and ?_ (Eventually.and ?_ ?_))
    · exact ((by fun_prop : Continuous fun c : ℝ ↦ (L₁ h : ℝ) * (Real.sqrt N * c))
        |>.continuousAt.eventually_lt_const (by simpa using hd)).mono fun _ ↦ le_of_lt
    · exact (by fun_prop : Continuous fun c : ℝ ↦ Real.sqrt N * (4 * (2 * h + 1) ^ 2 * c))
        |>.continuousAt.eventually_lt_const (by simp)
    · exact ((by fun_prop : Continuous fun c : ℝ ↦ K * (Real.sqrt N * c))
        |>.continuousAt.eventually_lt_const (by simpa using hr.pos)).mono fun _ ↦ le_of_lt
  obtain ⟨c, hc, hcd, hL, hloop, hK⟩ := (eventually_mem_nhdsWithin.and ev).exists
  change 0 < c at hc
  refine ⟨c, hc, hcd, fun q hq hq₁ ↦ ⟨?_, ?_⟩⟩
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hL hq
  intro n _ hn U hU y μ ν hp
  have hs : RegB y h ∪ RegB (cPlus y ν h) h ⊆ boxes h y μ ν :=
    Set.union_subset_union (regB_subset_boxR y μ) (regB_subset_boxR _ μ)
  have hP := hp.mono hs le_rfl
  have hqc := mul_le_of_le_one_right hc.le hq₁
  refine ⟨avgM_mem_unitaryGroup hU.gauge
    (loopsGood_of_plaqBoundHS hU.gauge (hP.mono Set.Subset.rfl hqc) hloop), ?_⟩
  have hsub : boxR y (loB h) (hiB h ν) ⊆ RegB y h ∪ RegB (cPlus y ν h) h := by
    intro z hz
    have e : hiB h ν = hiD h ν ν := by ext; simp [hiB, hiD]
    rw [e] at hz
    exact mem_of_inBox Set.subset_union_left Set.subset_union_right
      (bm_or_bp_of_mem_boxR (by omega) hz)
  have hpl := (hP.mono hsub le_rfl).plaqBound
  have he : K * (Real.sqrt N * (c * q)) ≤ r * q := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hK hq
  have H := norm_avgM_sub_hol_segZ_le (GaugeGroup.lieInput_of_isClosed hG) hr hU
    (by positivity) hpl (he.trans (mul_le_of_le_one_right hr.pos.le hq₁))
  rw [segZ_nat] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_of_le_one_left hq hr.lt_one.le)) (by positivity))

/-- The dimensionless estimates in Supplement `lem:moved-average`(iii). -/
private theorem exists_norm_Crem_difference_le [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) (h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 4 ≤ n →
      ∀ (U : Config N n), IsGField G U → ∀ (y : Site n) (μ ν : Fin 4) (q b : ℝ),
      0 ≤ q → q ≤ 1 → 0 ≤ b → b ≤ c →
      PlaqBoundHS U (boxes h y μ ν) (c * q) →
      ∀ B : Form1 N n,
      (∀ i z, z ∈ boxes h y μ ν → z + unit n i ∈ boxes h y μ ν → ‖B i z‖ ≤ b) →
      (∀ i z, PlaqIn (boxes h y μ ν) i ν z →
        ‖Ad (U ν z) (B i (z + unit n ν)) - B i z‖ ≤ q * b / L₁ h) →
      IsU (avgM U y ν h) ∧ ‖Crem U B y μ h‖ ≤ C * b ^ 2 ∧
      ‖Ad (avgM U y ν h) (Crem U B (cPlus y ν h) μ h) - Crem U B y μ h‖ ≤
        C * q * b ^ 2 := by
  obtain ⟨d, C, hd, hC, H⟩ := exists_Crem_comparison G hG h
  obtain ⟨c, hc, hcd, hT⟩ := exists_transport_threshold G hG h hd
  refine ⟨c, Real.pi * C + C, hc, by positivity, ?_⟩
  intro n _ hn U hU y μ ν q b hq hq₁ hb hbc hp B hB hΔ
  obtain ⟨hδ, ht⟩ := hT q hq hq₁
  obtain ⟨hM, hseg⟩ := ht hn U hU y μ ν hp
  -- Pull the second box back to the first and transport its data along parallel segments.
  let v := L₁ h • unit n ν
  let u (z) := U.hol (seg ν true z (L₁ h))
  have hu (z) : IsU (u z) := hol_isU hU.gauge _
  have hP := hp.mono Set.Subset.rfl (mul_le_mul_of_nonneg_right hcd hq)
  have hv {z} (hz : z ∈ box₁ h y μ) : z + v ∈ boxes h y μ ν := mem_boxes ν hz le_rfl
  have hV : PlaqBoundHS (translate U (-v)) (box₁ h y μ) (d * q) := by
    intro i j z hz
    rw [plaq_translate, sub_neg_eq_add]
    apply hP
    exact ⟨hv hz.1, by rw [add_right_comm]; exact hv hz.2.1,
      by rw [add_right_comm]; exact hv hz.2.2.1,
      by rw [add_right_comm z v, add_right_comm _ v]; exact hv hz.2.2.2⟩
  have mem {z} (hz : InBoxB y h μ z) : z ∈ box₁ h y μ :=
    mem_of_inBox (regB_subset_boxR _ _) (regB_cPlus_subset_boxR _ _) hz
  have hg (i z) (hz : BoxBond y h μ i z) :=
    (norm_gauge_translate_le hU.gauge (by positivity) hp.plaqBound ν i z (L₁ h)
      fun j hj ↦ ⟨mem_boxes ν (mem hz.1) hj, mem_boxes ν (mem hz.2) hj⟩).trans hδ
  have he (i z) (hz : BoxBond y h μ i z) :
      ‖Ad (u z) (translateForm (-v) B i z) - B i z‖ ≤ q * b := by
    rw [translateForm_apply, sub_neg_eq_add]
    refine (norm_seg_sub hU.gauge ν (B i) z (d := q * b / L₁ h) (L₁ h)
      (fun j hj ↦ hΔ i _ ?_)).trans_eq (by field_simp)
    rw [PlaqIn, add_right_comm z (j • unit n ν) (unit n i),
      add_assoc z (j • unit n ν), add_assoc (z + unit n i), ← succ_nsmul]
    exact ⟨mem_boxes ν (mem hz.1) hj.le, mem_boxes ν (mem hz.2) hj.le,
      mem_boxes ν (mem hz.1) hj, mem_boxes ν (mem hz.2) hj⟩
  obtain ⟨h₀, h₁, h₂⟩ := H hn U (translate U (-v)) hU.gauge (fun i z ↦ hU.gauge i _)
    y μ q b hq hq₁ hb (hbc.trans hcd) (hP.mono Set.subset_union_left le_rfl) hV u hu hg
    B (translateForm (-v) B) (fun i z hz ↦ hB i z (.inl (mem hz.1)) (.inl (mem hz.2)))
    (fun i z hz ↦ by
      rw [translateForm_apply, sub_neg_eq_add]
      exact hB i _ (hv (mem hz.1)) (by rw [add_right_comm]; exact hv (mem hz.2))) he
  -- Undo the translation and replace the straight transport at the base by the average.
  have e := Crem_translate U B (-v) (cPlus y ν h) μ h
  rw [show cPlus y ν h + -v = y by rw [cPlus_eq]; exact add_neg_cancel_right _ _] at e
  rw [e] at h₁ h₂
  refine ⟨hM, h₀.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    (by positivity)) (sq_nonneg _)), ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Ad (u y) _) _).trans
    ((add_le_add (norm_Ad_sub_Ad_le hM (hu y) _) h₂).trans ?_)
  calc
    _ ≤ 2 * (Real.pi / 2 * q) * (C * b ^ 2) + C * q * b ^ 2 := by gcongr
    _ = _ := by ring

local notation "M₁" => firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat))

/-- Supplement `lem:moved-average`(iii), at any unit `t ≥ La`.

* The averaged transport `Ũ` is unitary on the coarse `ν`-bond.
* The remainder satisfies `t ‖r₁‖ ≤ C L⁻² (La/t) ρ²` at the given `μ`-bond.
* Its covariant difference satisfies `t² ‖∇_Ũ,ν r₁‖ ≤ C L⁻² (La/t) ρ²` there.

Only the two boxes enter. The `ν` difference is read when both bonds lie in their union, even for
`i = ν` (`PlaqIn` tests only the four sites). The smallness condition on the
dimensionless field allows `ρ = 1` for sufficiently fine spacing. -/
theorem exists_norm_grad_firstRemainder_le [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (U : Config N (nn h m (k + 1) 0)), IsGField G U →
      ∀ (a t ρ ω : ℝ), 0 < a → L₁ h * a ≤ t → 0 ≤ ρ → a / t * ρ ≤ c →
      ω ≤ c * (L₁ h * a / t) →
      ∀ (X : Form1 N (nn h m (k + 1) 0)) (μ ν : Fin 4) (y : Site (nn h m (k + 1) 1)),
      PlaqBoundHS U (boxes h (up h m (k + 1) 0 y) μ ν) ω →
      (∀ i z, z ∈ boxes h (up h m (k + 1) 0 y) μ ν →
        z + unit _ i ∈ boxes h (up h m (k + 1) 0 y) μ ν → t * ‖X i z‖ ≤ ρ) →
      (∀ i z, PlaqIn (boxes h (up h m (k + 1) 0 y) μ ν) i ν z →
        t ^ 2 * ‖gradU a U X (ν, i) z‖ ≤ ρ) →
      IsU (M₁ U ν (y.cast (nn_succ_succ h m k 0))) ∧
      t * ‖firstRemainder U a X μ (y.cast (nn_succ_succ h m k 0))‖ ≤
        C * (L₁ h : ℝ)⁻¹ ^ 2 * (L₁ h * a / t) * ρ ^ 2 ∧
      t ^ 2 * ‖gradU ((L₁ h : ℂ) * a) (M₁ U) (firstRemainder U a X) (ν, μ)
        (y.cast (nn_succ_succ h m k 0))‖ ≤
        C * (L₁ h : ℝ)⁻¹ ^ 2 * (L₁ h * a / t) * ρ ^ 2 := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_Crem_difference_le G hG h
  refine ⟨c, C, hc, hC, ?_⟩
  intro m k hmk U hU a t ρ ω ha hat hρ hsmall hω X μ ν y hp hX hgrad
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 := by
    simpa only [nn, Nat.sub_zero, Nat.add_assoc] using
      four_mul_add_four_le_nn hh hmk (Nat.succ_pos 0)
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hat
  -- The dimensionless comparison uses q = La/t and b = (a/t)ρ.
  have hq := (div_le_one ht).mpr hat
  let w := up h m (k + 1) 0 y
  have hB (i z) (hz : z ∈ boxes h w μ ν) (hz' : z + unit _ i ∈ boxes h w μ ν) :
      ‖((a : ℂ) • X) i z‖ ≤ a / t * ρ := by
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact le_trans (le_of_eq (by field_simp : a * ‖X i z‖ = a / t * (t * ‖X i z‖)))
      (mul_le_mul_of_nonneg_left (hX i z hz hz') (by positivity))
  have hD (i z) (hz : PlaqIn (boxes h w μ ν) i ν z) :
      ‖Ad (U ν z) (((a : ℂ) • X) i (z + unit _ ν)) - ((a : ℂ) • X) i z‖ ≤
        L₁ h * a / t * (a / t * ρ) / L₁ h := by
    have hd := hgrad i z hz
    simp only [gradU, Dfw, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg ha.le] at hd
    rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Ad_smul,
      ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    field_simp at hd ⊢
    linarith
  obtain ⟨hM, h₀, h₁⟩ := H hn U hU w μ ν _ _ (by positivity) hq (by positivity)
    hsmall (hp.mono Set.Subset.rfl hω) _ hB hD
  rw [firstAverage, Config.cast_apply_cast, Mcfg_LogM]
  refine ⟨hM, ?_, ?_⟩
  · rw [firstRemainder_apply, norm_smul, norm_inv, norm_mul, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ (by positivity))
      ht.le).trans_eq ?_
    field_simp
  · rw [gradU, Dfw, ← Site.cast_add_unit, firstRemainder_apply, firstRemainder_apply,
      Config.cast_apply_cast, Mcfg_LogM, ← cPlus_up (Nat.succ_pos k), Ad_smul, ← smul_sub,
      norm_smul, norm_smul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)) (sq_nonneg t)).trans_eq ?_
    field_simp

/-- Supplement `lem:moved-average`(iii), the scaled norm on the whole torus.
Core `eq:scaled-norms` adds the scaled suprema to `holder1`. Its distance unit
is `L^j` coarse steps, so one may take `t = L^j (La)` or any larger unit. -/
theorem exists_holder1_firstRemainder_le [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k : ℕ}, 1 ≤ m + k →
      ∀ (U : Config N (nn h m (k + 1) 0)), IsGField G U →
      ∀ (a t ρ ω : ℝ), 0 < a → L₁ h * a ≤ t → 0 ≤ ρ → a / t * ρ ≤ c →
      ω ≤ c * (L₁ h * a / t) → PlaqBoundHS U Set.univ ω →
      ∀ X : Form1 N (nn h m (k + 1) 0), t * ‖X‖ ≤ ρ → t ^ 2 * ‖gradU a U X‖ ≤ ρ →
      ∀ (j : ℕ) (β : ℝ), 0 ≤ β → (L₁ h : ℝ) ^ j * (L₁ h * a) ≤ t →
      t * ‖firstRemainder U a X‖ +
        t ^ 2 * ‖gradU ((L₁ h : ℂ) * a) (M₁ U) (firstRemainder U a X)‖ +
        t ^ 2 * holder1 ((L₁ h : ℂ) * a) (L₁ h) j (M₁ U) β (firstRemainder U a X) ≤
        2 * C * (L₁ h : ℝ)⁻¹ ^ 2 * (L₁ h * a / t) ^ (1 - β) * ρ ^ 2 := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_grad_firstRemainder_le G hG h hh
  refine ⟨c, 2 * C, hc, by positivity, ?_⟩
  intro m k hmk U hU a t ρ ω ha hat hρ hsmall hω hp X hX hD j β hβ hj
  have ha₀ : 0 < L₁ h * a := by positivity
  have ht := ha₀.trans_le hat
  let V := M₁ U
  let A := firstRemainder U a X
  let F := gradU ((L₁ h : ℂ) * a) V A
  let q : ℝ := L₁ h * a / t
  let M := C * (L₁ h : ℝ)⁻¹ ^ 2 * q * ρ ^ 2
  have hq : 0 < q := div_pos ha₀ ht
  have hM : 0 ≤ M := by unfold M; positivity
  have hpt (μ ν : Fin 4) (z : Site (nn h m k 0)) :
      IsU (V ν z) ∧ t * ‖A μ z‖ ≤ M ∧ t ^ 2 * ‖F (ν, μ) z‖ ≤ M := by
    obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ h m k 0) z
    refine H hmk U hU a t ρ ω ha hat hρ hsmall hω X μ ν y
      (hp.mono (Set.subset_univ _) le_rfl) (fun i x _ _ ↦ ?_) fun i x _ ↦ ?_
    · exact (mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm _ _).trans (norm_le_pi_norm X i)) ht.le).trans hX
    · exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans
        (norm_le_pi_norm (gradU a U X) (ν, i))) (sq_nonneg t)).trans hD
  have hV : V.IsGaugeField := fun ν z ↦ (hpt 0 ν z).1
  have hA : t * ‖A‖ ≤ M := by
    rw [← le_div_iff₀' ht, pi_norm_le_iff_of_nonempty]
    exact fun μ ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun z ↦
      (le_div_iff₀' ht).mpr (hpt μ 0 z).2.1
  have hF : t ^ 2 * ‖F‖ ≤ M := by
    rw [← le_div_iff₀' (sq_pos_of_pos ht), pi_norm_le_iff_of_nonempty]
    exact fun p ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun z ↦
      (le_div_iff₀' (sq_pos_of_pos ht)).mpr (hpt p.2 p.1 z).2.2
  have h₁ : 1 ≤ q⁻¹ ^ β :=
    Real.one_le_rpow ((one_le_inv₀ hq).mpr ((div_le_one ht).mpr hat)) hβ
  have h₂ : ((L₁ h : ℝ) ^ j) ^ β ≤ q⁻¹ ^ β := by
    apply Real.rpow_le_rpow (by positivity) _ hβ
    rw [show q⁻¹ = t / (L₁ h * a) from inv_div _ _]
    exact (le_div_iff₀ ha₀).mpr hj
  have h₃ := holderNorm_le_two_mul hV (Nat.succ_pos _) j hβ F (l := L₁ h)
  change t * ‖A‖ + t ^ 2 * ‖F‖ + t ^ 2 * holderNorm (L₁ h) j V β F ≤ _
  calc
    _ ≤ M + M + t ^ 2 * (2 * ((L₁ h : ℝ) ^ j) ^ β * ‖F‖) := by gcongr
    _ = 2 * 1 * M + 2 * ((L₁ h : ℝ) ^ j) ^ β * (t ^ 2 * ‖F‖) := by ring
    _ ≤ 2 * q⁻¹ ^ β * M + 2 * q⁻¹ ^ β * M := by gcongr
    _ = _ := by
      rw [Real.rpow_sub hq, Real.rpow_one, Real.inv_rpow hq.le]
      unfold M q
      ring

end MultiscaleAverages

end CoreLean
