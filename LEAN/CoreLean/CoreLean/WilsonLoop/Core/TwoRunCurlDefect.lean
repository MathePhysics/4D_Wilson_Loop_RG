module

public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.RetainedUnitLinearisingStep
import CoreLean.WilsonLoop.Core.CurlLieValues
import CoreLean.WilsonLoop.Core.CurrentLocality
import CoreLean.WilsonLoop.Core.CurrentRemainderOn
import CoreLean.WilsonLoop.Core.MovedAverageCurvature
import CoreLean.WilsonLoop.Core.TwoRunCubeComplex
import CoreLean.WilsonLoop.Core.TwoRunCurlHolder
import CoreLean.WilsonLoop.Core.TwoRunFirstAverageRegion
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunNeighbouringFields
import CoreLean.WilsonLoop.Core.TwoRunResponseSamples
import CoreLean.WilsonLoop.Core.WeightedNormSums

/-!
# The first entry of the gradient defect of two runs

## Main statements

* `TwoRunStep.exists_curl_defect` constructs the two-form for the first entry of Supplement
  `eq:two-run-gradient-triple` in `prop:two-run-gradients`.
* `TwoRunStep.exists_curvDefect_le_sq_of_unshift` bounds the difference of the curvature
  increments by a multiple of `(α + r)²(a₀/a_n)` in scaled units.
* `TwoRunStep.exists_curvDefect_le_of_unshift` gives the linear bound used for the first
  entry and in the comparison of `μ₁`.
* `TwoRunStep.firstQ2_quadB_apply` evaluates the two-form average at a site of run A.
* `TwoRunStep.IsParameter.hs_plaq_quadB_le_of_dinf_le` bounds plaquettes within
  `3h + 1` fine steps of a block centre near `Z^B(σ)`.

## Proof

The regular part is the curl of `e_T(A') - r₁(T^B(A'))`, which has a global bound even for
an unsupported argument. Near `Z^A(σ)` the remaining terms gain `a₀/a_n` in the supremum
by `lem:curl-average` and the curvature and remainder estimates for `lem:moved-average`.
A cutoff on the scale `a_n` keeps the divergence on the required bonds.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkLocal WalkFamilies
  PairConcrete ConcretePairing LatticePaths Transports BlockHolonomies RegularAverages
  RelativeAverage Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

/-! ### The two comparisons on a plaquette -/

/-- The two-run form of `MultiscaleAverages.firstQ2_apply` evaluates the average of Supplement
`eq:two-form-average` at a site of run A on the first coarse lattice of run B. -/
theorem firstQ2_quadB_apply (T : TwoRunStep hG ν) (K : Form2 N (nn (hS T.A) T.A.mT (T.A.k + 1) 0))
    (i j : Fin 4) (x : Site (SequenceAverages.N0 T.A)) :
    firstQ2 (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U K i j x =
      Q2step (hS T.A) T.A.mT (T.A.k + 1) 0 T.quadB.U K i j
        (x.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0).symm) :=
  Form2.cast_apply_eq (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) _ i j x

/-- The plaquette estimate of Supplement `def:two-run-step`(iv) within `3h + 1` fine steps
of a block centre within `2a_n` of `Z^B(σ)`, as used in `prop:two-run-gradients`. -/
theorem IsParameter.hs_plaq_quadB_le_of_dinf_le {T : TwoRunStep hG ν}
    {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
    {s : Tor (ellT T.A.L T.A.mT) → ℂ} (hs : T.IsParameter Yc σ s)
    {p : Tor (ellT T.A.L T.A.mT)} (hp : p ∈ T.zB Yc σ)
    {y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)}
    (hx : dist (T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))) p ≤ 2 * T.spacing)
    {ρ : ℝ} (hα : T.α ≤ ρ) (κ κ' : Fin 4) (z : Site (SequenceAverages.N0 T.shift.fine))
    (hz : dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ 3 * hS T.A + 1) :
    CoreLean.hs ((plaq T.quadB.U κ κ' z).val - 1) ≤ ρ * (a0 T.shift.fine / T.spacing) ^ 2 := by
  have hz' : dist (T.shift.fine.ef z) p ≤ 4 * T.spacing := by
    have hd := T.shift.dist_fine_ef_le_of_dinf_up_le (j := 2) (hz.trans (by omega))
    refine (dist_triangle _ _ _).trans ((add_le_add hd hx).trans ?_)
    push_cast
    linarith only [T.a0_le_spacing]
  have he := T.isFullB.mem_enlargement_of_dist hp (hz'.trans
    (mul_le_mul_of_nonneg_left ((T.A.sp_shift T.n).ge.trans
      (T.shift.fine.sp_mono (Nat.le_succ _))) (by norm_num)))
  exact (hs.hs_plaq_quadB_le he κ κ').trans (mul_le_mul_of_nonneg_right hα (sq_nonneg _))

variable (hG ν) in
/-- The first two brackets and the averaging error in the third bracket of the first entry
in Supplement `prop:two-run-gradients`. The moved field and the argument of the curl may differ.
Taking the moved field zero gives the comparison of the backgrounds. -/
theorem exists_local_curl_bounds (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ (T : TwoRunStep hG ν)
      (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
      (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ ρ, T.α ≤ ρ → ρ ≤ c →
      ∀ x, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 2 * T.spacing) → ∀ i j : Fin 4,
      (∀ X : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ z, X μ z ∈ G.lie) →
        (∀ μ κ z, T.spacing * ‖X μ z‖ +
          T.spacing ^ 2 * ‖Dfw (aC T.shift.fine) T.quadB.U κ (X μ) z‖ ≤ ρ) →
        T.spacing ^ 2 * ‖curv (aC T.A) hG (expMul (aC T.A)
            (firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
              (a0 T.shift.fine) X) T.quadA.U) i j x -
          firstQ2 (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (curv (aC T.shift.fine) hG (expMul (aC T.shift.fine) X T.quadB.U)) i j x‖ ≤
          C * ρ ^ 2 * (a0 T.A / T.spacing)) ∧
      ∀ A', T.normB A' ≤ ρ →
        T.spacing ^ 2 * ‖D1 (aC T.A) T.quadA.U (T.shift.fieldMap T.quadB.U A') i j x -
          firstQ2 (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (D1 (aC T.shift.fine) T.quadB.U A') i j x‖ ≤ D * ρ ^ 2 * (a0 T.A / T.spacing) := by
  let h := max 1 ((ν.L - 1) / 2)
  obtain ⟨c, C, hc, hC, H⟩ :=
    exists_sq_mul_norm_curv_firstMovedField_sub_Q2step_le hG hGc h (le_max_left _ _)
  obtain ⟨d, D, hd, hD, J⟩ := exists_norm_D1_Qstep_sub_Q2step_le N h
  refine ⟨min c d, lt_min hc hd, C, D, hC, hD, ?_⟩
  intro T Yc σ s hs ρ hα hρ x hx i j
  have hL : T.A.L = 2 * hS T.A + 1 := L_eq T.A
  have := T.twelve_le_L
  have eh : h = hS T.A := by unfold h; rw [← T.L_eq]; omega
  rw [eh] at H J
  obtain ⟨p, hp, hx⟩ := hx
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
  have ha := a0_pos T.shift.fine
  have ht := T.spacing_pos
  have hρ₀ := T.α_nonneg.trans hα
  have hLa : ((2 * hS T.A + 1 : ℕ) : ℝ) * a0 T.shift.fine = a0 T.A := by
    rw [← hL, ← T.shift.a0_eq_mul_a0_fine]
  have hmk : 1 ≤ T.A.mT + T.A.k := by have := T.A.one_le_mT; omega
  have hP := hs.hs_plaq_quadB_le_of_dinf_le hp hx hα
  constructor
  · intro X hX hsize
    have hF := H hmk T.quadB.U T.gauge X hX ha (hLa.le.trans T.a0_le_spacing) hρ₀
      (le_min_iff.mp hρ).1 y i j hP fun μ κ z _ ↦ hsize μ κ z
    rw [hLa] at hF
    rw [T.firstQ2_quadB_apply, Site.cast_symm_cast]
    exact hF
  intro A' hA
  rw [T.firstQ2_quadB_apply, Site.cast_symm_cast]
  rcases eq_or_ne i j with rfl | hij
  · let U : Config N (nn (hS T.A) T.A.mT (T.A.k + 1) 0) := T.quadB.U
    have he : D1 (aC T.shift.fine) U A' i i = fun _ ↦ 0 := funext fun _ ↦ sub_self _
    rw [Q2step_apply U, he, meanTransport_zero (U := U), smul_zero, D1, sub_self, sub_self,
      norm_zero, mul_zero]
    have := a0_pos T.A
    positivity
  have hn : 4 * hS T.A + 4 ≤ nn (hS T.A) T.A.mT (T.A.k + 1) 0 :=
    four_mul_add_four_le_nn (by omega) T.A.one_le_mT (Nat.succ_pos _)
  have hn₁ : 4 * hS T.A + 2 ≤ SequenceAverages.N0 T.shift.fine :=
    (by omega : 4 * hS T.A + 2 ≤ 4 * hS T.A + 4).trans hn
  have hq := (div_le_one ht).2 T.a0_fine_le_spacing
  have hω := (mul_le_of_le_one_right hρ₀ (pow_le_one₀ (n := 2)
    (div_pos ha ht).le hq)).trans (le_min_iff.mp hρ).2
  let V := Mcfg (hS T.A) T.A.mT (T.A.k + 1) (fun _ ↦ True) (fun W ↦ LogM W.val) 0 T.quadB.U
  have hc := J (Nat.succ_pos T.A.k) hn T.gauge.gauge (V' := V) (A := A') (y := y)
    (aC T.shift.fine) hij (by positivity) hω (by positivity : 0 ≤ ρ / T.spacing)
    (fun κ κ' z hz ↦ hP κ κ' z
      (dinf_le_of_rep_le (by omega) (rep_le_of_mem_boxR_hiD hn₁ hz.1)))
    (Mcfg_LogM _ _ _ _ _ _ _) (Mcfg_LogM _ _ _ _ _ _ _)
    fun κ z _ _ ↦ (le_div_iff₀' ht).2 ((le_add_of_nonneg_right (by positivity)).trans
      ((T.sample_le_normB A' κ κ z z).trans hA))
  have e : aC T.A = aC T.shift.fine * (2 * hS T.A + 1 : ℕ) := by
    unfold aC
    rw [← hLa, Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm]
  rw [e, show D1 _ T.quadA.U (T.shift.fieldMap T.quadB.U A') i j _ = _ from
    D1_cast (nn_succ_succ _ _ _ 0) _ V (Qstep _ _ _ _ T.quadB.U A') i j y]
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans ?_
  rw [aC, Complex.norm_real, Real.norm_of_nonneg ha.le]
  calc _ = D * ρ ^ 2 * (a0 T.shift.fine / T.spacing) := by field_simp
    _ ≤ _ := by
      gcongr
      rw [T.shift.a0_eq_mul_a0_fine]
      exact le_mul_of_one_le_left ha.le (by exact_mod_cast T.A.Lpos)

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
  {A' : Form1 N (SequenceAverages.N0 T.shift.fine)}

/-- The difference of the first entries in Supplement `prop:two-run-gradients` near
`Z^A(σ)`, using only the bonds of `Y(σ)` for the argument of run A. -/
private theorem curl_defect_mem_and_swap (hA : ∀ κ z, A' κ z ∈ G.lieC)
    (hB : ∀ κ, ∀ z ∈ SequenceOperators.bondsOf (T.sitesA Yc σ) κ,
      T.shiftedArgument Yc σ s A' κ z ∈ G.lieC)
    {x : Site (SequenceAverages.N0 T.A)}
    (hx : T.A.ef x ∈ retainedTripleSetEnlargement (S := T.A) (T.zA Yc σ))
    (hU : ∀ κ, T.quadA.U κ x ∈ G.carrier) (i j : Fin 4) :
    ((T.shift.sourceMap T.quadB.U (T.gradientSourceB Yc σ s A')).1 -
      (T.gradientSourceA Yc σ s A').1) i j x ∈ G.lieC ∧
    ((T.shift.sourceMap T.quadB.U (T.gradientSourceB Yc σ s A')).1 -
      (T.gradientSourceA Yc σ s A').1) i j x =
      -((T.shift.sourceMap T.quadB.U (T.gradientSourceB Yc σ s A')).1 -
        (T.gradientSourceA Yc σ s A').1) j i x := by
  have hp := ParameterFamilies.plaqIn_of_mem_enlargement (E := T.famA)
    T.termsA.three_le T.twelve_le_L hx
  have h₁ : (T.gradientSourceA Yc σ s A').1 i j x ∈ G.lieC ∧
      (T.gradientSourceA Yc σ s A').1 i j x = -(T.gradientSourceA Yc σ s A').1 j i x :=
    curl_mem_and_swap (hG := hG) (a := aC T.A)
      (W := T.famA.movedConfig Yc σ s T.quadA (T.shiftedArgument Yc σ s A')) hU
      (fun κ ↦ hB κ x ⟨(hp κ κ).1, (hp κ κ).2.1⟩)
      (fun κ κ' ↦ hB κ _ ⟨(hp κ' κ).2.1, (hp κ' κ).2.2.2⟩) i j
  have h₂ (z) : (T.gradientSourceB Yc σ s A').1 i j z ∈ G.lieC ∧
      (T.gradientSourceB Yc σ s A').1 i j z = -(T.gradientSourceB Yc σ s A').1 j i z :=
    curl_mem_and_swap (hG := hG) (a := aC T.shift.fine)
      (W := T.famB.movedConfig Yc σ s T.quadB A') (fun κ ↦ T.gauge κ z)
      (fun κ ↦ hA κ z) (fun κ _ ↦ hA κ _) i j
  exact firstQ2_sub_mem_and_swap hG (h := hS T.A) (m := T.A.mT) (k := T.A.k)
    (K := (T.gradientSourceB Yc σ s A').1) (J := (T.gradientSourceA Yc σ s A').1)
    (i := i) (j := j) (x := x) T.gauge h₂ h₁

/-! ### The regular curl and the cutoff -/

/-- The local Hölder estimate for the first entry of Supplement `prop:two-run-gradients`.
The regular part is the curl of `E`. The rest is small in the supremum on `Y`. A gauge field
agreeing with the background within one spacing of `Y` suffices for the transports. -/
private theorem holder_curl_le_of_split {Y : Set (Tor (ellT T.A.L T.A.mT))}
    {V : Config N (SequenceAverages.N0 T.A)} (hV : V.IsGaugeField)
    (heq : ∀ x, T.A.ef x ∈ Y → ∀ z, dinf z x ≤ T.A.L ^ T.n → ∀ μ, T.quadA.U μ z = V μ z)
    {F : Form2 N (SequenceAverages.N0 T.A)} {E : Form1 N (SequenceAverages.N0 T.A)}
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hE : T.normA E ≤ M * T.ε)
    (hF : ∀ x, T.A.ef x ∈ Y → ∀ i j,
      T.spacing ^ 2 * ‖F i j x - D1 (aC T.A) T.quadA.U E i j x‖ ≤ B * (a0 T.A / T.spacing)) :
    retainedTripleSetHolder (S := T.A) Y V (fun _ ↦ 1) ν.β (-2)
      (fun i : Fin 4 × Fin 4 ↦ F i.1 i.2) ≤
        ((2 + 12 * (ν.L : ℝ) ^ 2) * M + 3 * B) * T.ε := by
  have ha := a0_pos T.A
  have ht := T.spacing_pos
  have hε := T.ε_pos
  have hq := div_pos ha ht
  have hu : (a0 T.A * (T.A.L : ℝ) ^ T.n) ^ (-(-2 : ℝ)) = T.spacing ^ 2 := by
    rw [neg_neg, Real.rpow_two, spacing, sp, mul_comm]
  let R := D1 (aC T.A) T.quadA.U E
  refine (retainedTripleSetHolder_le_of_split (ι := Fin 4 × Fin 4)
    (Y := Y) (σ := -2) (f := fun i ↦ F i.1 i.2) (R := fun i ↦ R i.1 i.2)
    (P := fun i x ↦ F i.1 i.2 x - R i.1 i.2 x) (M := 2 * (M * T.ε))
    (H := 12 * (ν.L : ℝ) ^ 2 * (M * T.ε)) (b := B * (a0 T.A / T.spacing))
    T.isFullA.sc_eq hV ν.β_pos.le (by positivity) (by positivity) (by positivity)
    (fun _ _ _ ↦ by rw [add_comm, sub_add_cancel]) ?_ ?_ ?_).trans ?_
  · intro i x _
    have h (κ μ : Fin 4) : T.spacing ^ 2 * ‖Dfw (aC T.A) T.quadA.U κ (E μ) x‖ ≤ M * T.ε :=
      (le_add_of_nonneg_left (mul_nonneg ht.le (norm_nonneg _))).trans
        ((T.sample_le_normA E μ κ x x).trans hE)
    rw [hu, two_mul]
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans
      ((mul_add _ _ _).le.trans (add_le_add (h i.1 i.2) (h i.2 i.1)))
  · exact fun i x hx ↦ hu ▸ hF x hx i.1 i.2
  · intro i x y γ _ hy hγ hd hlen
    have he : T.quadA.U.hol γ = V.hol γ := by
      refine StraightExtension.hol_congr_of γ fun b hb ↦ ?_
      obtain ⟨h₁, h₂⟩ := between_of_shortest hγ b hb
      have he' (z) (hz : d1 x z + d1 z y = d1 x y) := heq y hy z
        ((dinf_le_d1 z y).trans (by omega))
      obtain ⟨z, μ, _ | _⟩ := b
      · exact congrArg (·⁻¹) (he' _ h₂ μ)
      · exact he' _ h₁ μ
    have hAd (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (T.quadA.U.hol γ) Z‖ ≤ 2 * ‖Z‖ := by
      rw [he, SupportCont.opNorm_Ad_unitary (hol_isU hV _), two_mul]
      exact le_add_of_nonneg_right (norm_nonneg _)
    have hRM : 10 * (T.A.L : ℝ) ≤ ((T.A.R * T.A.L ^ T.A.mM : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right T.A.L (show 10 ≤ 12 by norm_num)).trans
        (T.famA.hR.trans (Nat.le_mul_of_pos_right _ (pow_pos T.A.Lpos _)))
    have hw (z) : pfWeight T.A 0 z = fun _ ↦ 1 := by funext; simp [pfWeight]
    have h (κ μ : Fin 4) := (bounds_of_responseNorm_le (S := T.A) (r := 0) (M := M * T.ε)
      hRM le_rfl ν.β_pos.le ν.β_lt_one.le T.quadA.U E x (by rw [hw]; exact hE)).2.2
      κ μ y γ (by rintro rfl; simp only [d1_self, lt_self_iff_false] at hd)
      (by rwa [T.isFullA.sc_eq]) hγ hAd
    simp only [T.vectorBlockSpacing_A, T.isFullA.sc_eq, zero_mul, Real.exp_zero, mul_one] at h
    simp only [hu, ← he, R, D1, Ad_sub]
    rw [sub_sub_sub_comm]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add]
    exact (add_le_add (h i.1 i.2) (h i.2 i.1)).trans_eq (by rw [T.L_eq]; ring)
  · have hpow : ((T.A.L : ℝ) ^ T.n) ^ ν.β = ((a0 T.A / T.spacing) ^ ν.β)⁻¹ := by
      rw [← Real.inv_rpow hq.le, inv_div, spacing, sp, mul_div_cancel_right₀ _ ha.ne']
    have hqβ : a0 T.A / T.spacing * ((T.A.L : ℝ) ^ T.n) ^ ν.β ≤ T.ε := by
      have h : (a0 T.A / T.spacing) ^ (1 - ν.β) ≤ T.ε :=
        Real.rpow_le_rpow_of_exponent_ge hq ((div_le_one ht).2 T.a0_le_spacing)
          ν.γu_le_one_sub_β
      rw [hpow, ← div_eq_mul_inv]
      simpa only [Real.rpow_sub hq, Real.rpow_one] using h
    linarith only [mul_le_mul_of_nonneg_left T.a0_div_spacing_le_ε hB,
      mul_le_mul_of_nonneg_left hqβ hB]

/-- Cut off the first entry at the scale `a_n`, preserving its divergence at the bonds in
`eq:two-run-gradient-triple`. All estimates of the small part are local to `Z^A(σ)`. -/
private theorem exists_curl_cutoff
    {F : Form2 N (SequenceAverages.N0 T.A)} {E : Form1 N (SequenceAverages.N0 T.A)}
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hE : T.normA E ≤ M * T.ε)
    (hU : ∀ x, (∃ p ∈ T.zA Yc σ, dist (T.A.ef x) p ≤ 3 * T.spacing) →
      ∀ μ, T.quadA.U μ x ∈ G.carrier)
    (hF : ∀ x, (∃ p ∈ T.zA Yc σ, dist (T.A.ef x) p ≤ 2 * T.spacing) → ∀ i j,
      F i j x ∈ G.lieC ∧ F i j x = -F j i x ∧
      T.spacing ^ 2 * ‖F i j x - D1 (aC T.A) T.quadA.U E i j x‖ ≤ B * (a0 T.A / T.spacing)) :
    ∃ K : Form2 N (SequenceAverages.N0 T.A),
      RetainedTripleSetLieSource (S := T.A) (G := G)
        (ParameterFamilies.region T.A T.m T.n Yc σ) (K, 0, 0) ∧
      retainedTripleSetSourceNorm (S := T.A) (ParameterFamilies.region T.A T.m T.n Yc σ)
        T.quadA.U (fun _ ↦ 1) ν.β (K, 0, 0) ≤
          3 * (((2 + 12 * (ν.L : ℝ) ^ 2) * M + 3 * B) * T.ε) ∧
      ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
        Ds2 (aC T.A) T.quadA.U K μ x = Ds2 (aC T.A) T.quadA.U F μ x := by
  classical
  have ht := T.spacing_pos
  have ha := a0_pos T.A
  let Z := {q | ∃ z ∈ T.zA Yc σ, dist q z ≤ 5 * a0 T.A}
  let Y := Metric.thickening T.spacing Z
  obtain ⟨χ, hχ, hχ₁⟩ := exists_isBlockCutoff T.isFullA.sc_eq Z
  have hnear (x) (hx : T.A.ef x ∈ Y) : ∃ p ∈ T.zA Yc σ, dist (T.A.ef x) p ≤ 2 * T.spacing := by
    obtain ⟨t, ⟨z, hz, htz⟩, hxt⟩ := Metric.mem_thickening_iff.1 hx
    exact ⟨z, hz, by linarith [dist_triangle (T.A.ef x) t z, T.thirteen_mul_a0_le_spacing]⟩
  have hreg (x) (hx : T.A.ef x ∈ Y) : T.A.ef x ∈ ParameterFamilies.region T.A T.m T.n Yc σ := by
    obtain ⟨p, hp, hd⟩ := hnear x hx
    have he := T.isFullA.mem_enlargement_of_dist hp (hd.trans (by
      have h : T.spacing ≤ sp T.A.L T.A.k (T.n + 1) := T.A.sp_mono (Nat.le_succ _)
      linarith))
    exact (ParameterFamilies.plaqIn_of_mem_enlargement (E := T.famA)
      T.termsA.three_le T.twelve_le_L he 0 0).1
  let K : Form2 N (SequenceAverages.N0 T.A) := fun i j x ↦ (χ x : ℂ) • F i j x
  have hzero (x) (hx : T.A.ef x ∉ Y) (i j) : K i j x = 0 := by
    simp only [K, hχ.eq_zero x hx, Complex.ofReal_zero, zero_smul]
  refine ⟨K, ⟨⟨?_, ?_, fun _ ↦ (G.lieCSubmodule hG).zero_mem,
    fun _ _ ↦ (G.lieCSubmodule hG).zero_mem⟩,
    fun x hx ↦ ⟨hzero x (mt (hreg x) hx), rfl, fun _ ↦ rfl⟩⟩, ?_, ?_⟩
  · intro i j x
    by_cases hx : T.A.ef x ∈ Y
    · exact (G.lieCSubmodule hG).smul_mem _ (hF x (hnear x hx) i j).1
    · change K i j x ∈ G.lieC
      rw [hzero x hx]
      exact (G.lieCSubmodule hG).zero_mem
  · intro i j x
    change K i j x = -K j i x
    by_cases hx : T.A.ef x ∈ Y
    · exact (congrArg ((χ x : ℂ) • ·) (hF x (hnear x hx) i j).2.1).trans (smul_neg _ _)
    · rw [hzero x hx, hzero x hx, neg_zero]
  · -- Extend the background only for estimating the norm.
    let V := RetainedUnit.gExt G T.quadA.U
    have hV : LatticeKappa.IsGField G V := RetainedUnit.gExt_isG G _
    have heq (x) (hx : T.A.ef x ∈ Y) (z) (hz : dinf z x ≤ T.A.L ^ T.n) (μ) :
        T.quadA.U μ z = V μ z := by
      obtain ⟨p, hp, hd⟩ := hnear x hx
      have hzx : dist (T.A.ef z) (T.A.ef x) ≤ T.spacing := by
        rw [dist_ef_eq, spacing, sp]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) ha.le
      exact (RetainedUnit.gExt_eq (hU z
        ⟨p, hp, by linarith [dist_triangle (T.A.ef z) (T.A.ef x) p]⟩ μ)).symm
    have hbound := holder_curl_le_of_split (T := T) (F := F) hV.gauge heq hM hB hE
      (fun x hx i j ↦ (hF x (hnear x hx) i j).2.2)
    have hcut := retainedTripleSetHolder_smul_le (S := T.A) (V := V) (w := fun _ ↦ 1)
      hχ (fun _ ↦ zero_le_one) ν.β_lt_one.le zero_le_one
      (fun _ _ _ γ _ _ _ A ↦ by rw [G.opNorm_Ad (hV.hol_mem γ), one_mul])
      (ParameterFamilies.region T.A T.m T.n Yc σ) (-2) (fun i : Fin 4 × Fin 4 ↦ F i.1 i.2)
    rw [retainedTripleSetSourceNorm_two_form,
      retainedTripleSetHolder_congr_of_support (V' := V) T.isFullA.sc_eq _ _
      (fun i x hx ↦ heq x (by_contra fun h ↦ hx (hzero x h i.1 i.2)))]
    rw [show (1 : ℝ) + 2 = 3 by norm_num] at hcut
    exact hcut.trans (mul_le_mul_of_nonneg_left hbound (by norm_num))
  · intro μ x hx
    obtain ⟨p, hp, hd⟩ := hx
    simp only [Ds2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : dist (T.A.ef (x - unit _ i)) (T.A.ef x) ≤ a0 T.A := by
      have h := WalkFamilies.dist_ef_add_unit (S := T.A) (x - unit _ i) i
      rwa [sub_add_cancel, dist_comm] at h
    have h₁ := hχ₁ x ⟨p, hp, by linarith⟩
    have h₂ := hχ₁ (x - unit _ i) ⟨p, hp, (dist_triangle _ (T.A.ef x) _).trans (by linarith)⟩
    simp only [Dbw, K, h₁, h₂, Complex.ofReal_one, one_smul]

/-! ### The difference of the first entries -/

variable (hG ν) in
/-- The quadratic bound for the difference of the two curvature brackets in Supplement
`prop:two-run-gradients`, at sites of run A within `2a_n` of `Z^B(σ)`. The Lie values, norm
bound and identity for the unshifted fields are assumed here (expected from
`lem:two-run-linearising` and the bounds on the triples). -/
theorem exists_curvDefect_le_sq_of_unshift (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ A', T.normB A' ≤ c →
      (∀ μ z, T.famB.unshift Yc σ s T.quadB A' μ z ∈ G.lie) →
      T.normB (T.famB.unshift Yc σ s T.quadB A') ≤ 2 * T.normB A' →
      T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
        firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
          (T.famB.unshift Yc σ s T.quadB A') →
      ∀ x, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 2 * T.spacing) → ∀ i j : Fin 4,
        T.spacing ^ 2 * ‖(T.shift.sourceMap T.quadB.U
            (curv (aC T.shift.fine) hG (T.famB.movedConfig Yc σ s T.quadB A') -
              curv (aC T.shift.fine) hG T.quadB.U, 0, 0)).1 i j x -
          (curv (aC T.A) hG (T.famA.movedConfig Yc σ s T.quadA (T.shiftedArgument Yc σ s A')) -
              curv (aC T.A) hG T.quadA.U) i j x‖ ≤
          C * (T.α + T.normB A') ^ 2 * (a0 T.A / T.spacing) := by
  obtain ⟨c, hc, C, _, hC, -, hcurl⟩ := exists_local_curl_bounds hG ν hGc
  refine ⟨c / 3, by positivity, 8 * C, by positivity, ?_⟩
  intro T hT Yc σ s hs A' hr hX hsize he x hx i j
  let X := T.famB.unshift Yc σ s T.quadB A'
  let ρ := T.α + 2 * T.normB A'
  have hα := T.α_nonneg
  have hr₀ := T.normB_nonneg A'
  have hαρ : T.α ≤ ρ := le_add_of_nonneg_right (by positivity)
  have hρ : ρ ≤ c := by unfold ρ; linarith only [hT, hr]
  have hXρ : T.normB X ≤ ρ := hsize.trans (le_add_of_nonneg_left hα)
  have hF := (hcurl T Yc σ s hs ρ hαρ hρ x hx i j).1
  -- The background comparison is the same estimate at the zero field.
  let B : Config N (nn (hS T.A) T.A.mT (T.A.k + 1) 0) := T.quadB.U
  have hU := hF (0 : Form1 N (nn (hS T.A) T.A.mT (T.A.k + 1) 0))
    (fun _ _ ↦ G.zero_mem_lie) fun μ κ z ↦ by
      simpa [Pi.zero_def, Dfw, Ad] using hα.trans hαρ
  rw [firstMovedField_zero B, expMul_zero_left, expMul_zero_left _ B] at hU
  let Q : Form2 N (SequenceAverages.N0 T.shift.fine) →ₗ[ℂ] Form2 N (SequenceAverages.N0 T.A) :=
    firstQ2 (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
  let F := curv (aC T.shift.fine) hG (T.famB.movedConfig Yc σ s T.quadB A')
  let U := curv (aC T.shift.fine) hG T.quadB.U
  let W := curv (aC T.A) hG (T.famA.movedConfig Yc σ s T.quadA (T.shiftedArgument Yc σ s A'))
  let V := curv (aC T.A) hG T.quadA.U
  have hW : T.spacing ^ 2 * ‖W i j x - Q F i j x‖ ≤ C * ρ ^ 2 * (a0 T.A / T.spacing) := by
    unfold W
    rw [ParameterFamilies.movedConfig_def, he]
    exact hF X hX fun μ κ z ↦ (T.sample_le_normB X μ κ z z).trans hXρ
  rw [IsLocalShift.sourceMap_fst]
  change T.spacing ^ 2 * ‖Q (F - U) i j x - (W - V) i j x‖ ≤ _
  simp only [map_sub, Pi.sub_apply]
  rw [sub_sub_sub_comm]
  calc
    _ ≤ T.spacing ^ 2 * (‖Q F i j x - W i j x‖ + ‖Q U i j x - V i j x‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)
    _ ≤ 2 * C * ρ ^ 2 * (a0 T.A / T.spacing) := by
      rw [mul_add, norm_sub_rev, norm_sub_rev (Q U i j x)]
      exact (add_le_add hW hU).trans_eq (by ring)
    _ ≤ 2 * C * (2 * (T.α + T.normB A')) ^ 2 * (a0 T.A / T.spacing) := by
      have := div_pos (a0_pos T.A) T.spacing_pos
      have hρ₀ : 0 ≤ ρ := hα.trans hαρ
      gcongr
      unfold ρ
      linarith only [hr₀, hα]
    _ = _ := by ring

variable (hG ν) in
/-- The linear bound for the curvature difference in Supplement `prop:two-run-gradients`,
under the same unshift hypotheses and on the same sites as
`exists_curvDefect_le_sq_of_unshift`. Restrict the threshold so that `α + r ≤ 1`. -/
theorem exists_curvDefect_le_of_unshift (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ A', T.normB A' ≤ c →
      (∀ μ z, T.famB.unshift Yc σ s T.quadB A' μ z ∈ G.lie) →
      T.normB (T.famB.unshift Yc σ s T.quadB A') ≤ 2 * T.normB A' →
      T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
        firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
          (T.famB.unshift Yc σ s T.quadB A') →
      ∀ x, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 2 * T.spacing) → ∀ i j : Fin 4,
        T.spacing ^ 2 * ‖(T.shift.sourceMap T.quadB.U
            (curv (aC T.shift.fine) hG (T.famB.movedConfig Yc σ s T.quadB A') -
              curv (aC T.shift.fine) hG T.quadB.U, 0, 0)).1 i j x -
          (curv (aC T.A) hG (T.famA.movedConfig Yc σ s T.quadA (T.shiftedArgument Yc σ s A')) -
              curv (aC T.A) hG T.quadA.U) i j x‖ ≤
          C * (T.α + T.normB A') * (a0 T.A / T.spacing) := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_curvDefect_le_sq_of_unshift hG ν hGc
  refine ⟨min c (1 / 2), by positivity, C, hC, ?_⟩
  intro T hT Yc σ s hs A' hr hX hsize he x hx i j
  obtain ⟨hT, hα⟩ := le_min_iff.mp hT
  obtain ⟨hr, hA⟩ := le_min_iff.mp hr
  exact (H T hT Yc σ s hs A' hr hX hsize he x hx i j).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (add_nonneg T.α_nonneg (T.normB_nonneg A'))
        (by linarith only [hα, hA]) two_ne_zero) hC) (div_pos (a0_pos T.A) T.spacing_pos).le)

variable (hG ν) in
/-- In the first entry of Supplement `prop:two-run-gradients`, remove the regular curl
`D_Ũ(e_T - r₁)`. The remaining two curvature errors, curl error and `D_Ũ r₁` gain `a₀/a_n`
near `Z^B(σ)`. The identities and bounds on the unshifted fields are inputs here. -/
private theorem exists_curl_remainder_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ A', T.normB A' ≤ c →
      (∀ μ z, T.famB.unshift Yc σ s T.quadB A' μ z ∈ G.lie) →
      T.normB (T.famB.unshift Yc σ s T.quadB A') ≤ 2 * T.normB A' →
      T.famA.unshift Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
        firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
          (T.famB.unshift Yc σ s T.quadB A') →
      ∀ x, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 2 * T.spacing) → ∀ i j,
        T.spacing ^ 2 * ‖((T.shift.sourceMap T.quadB.U (T.gradientSourceB Yc σ s A')).1 -
            (T.gradientSourceA Yc σ s A').1) i j x -
          D1 (aC T.A) T.quadA.U (T.shiftError Yc σ s A' - T.firstRemainderB Yc σ s A') i j x‖ ≤
          C * (T.α + T.normB A') * (a0 T.A / T.spacing) := by
  obtain ⟨b, hb, C, hC, hcurv⟩ := exists_curvDefect_le_of_unshift hG ν hGc
  obtain ⟨c, hc, _, D, -, hD, H⟩ := exists_local_curl_bounds hG ν hGc
  obtain ⟨d, hd, R, hR, J⟩ := exists_firstRemainder_le_of_dist hG ν hGc
  refine ⟨min b (min (min c d) 1 / 2), by positivity, C + D + 4 * R, by positivity, ?_⟩
  intro T hT Yc σ s hs A' hA hX hsize he x hx i j
  obtain ⟨hTb, hT⟩ := le_min_iff.mp hT
  obtain ⟨hAb, hA⟩ := le_min_iff.mp hA
  have hK := hcurv T hTb Yc σ s hs A' hAb hX hsize he x hx i j
  let X := T.famB.unshift Yc σ s T.quadB A'
  let ρ := T.α + T.normB A'
  have ha := T.α_nonneg
  have hr := T.normB_nonneg A'
  have ht := T.spacing_pos
  have hq := div_pos (a0_pos T.A) ht
  have hρ : ρ ≤ min (min c d) 1 := by unfold ρ; linarith only [hT, hA]
  obtain ⟨⟨hρc, hρd⟩, hρ₁⟩ : (_ ∧ _) ∧ _ := by simpa only [le_min_iff] using hρ
  have hαρ : T.α ≤ ρ := le_add_of_nonneg_right hr
  have hXle : T.normB X ≤ min (min c d) 1 := hsize.trans (by linarith only [hA])
  obtain ⟨⟨-, hXd⟩, hX₁⟩ : (_ ∧ _) ∧ _ := by simpa only [le_min_iff] using hXle
  have hD₁ := (H T Yc σ s hs ρ hαρ hρc x hx i j).2 A' (le_add_of_nonneg_left ha)
  obtain ⟨p, hp, hdist⟩ := hx
  have hrem := J T (hαρ.trans hρd) Yc σ s hs X hXd x
    ⟨p, hp, by linarith⟩
  have hDr : T.spacing ^ 2 * ‖D1 (aC T.A) T.quadA.U (T.firstRemainderB Yc σ s A') i j x‖ ≤
      4 * R * ρ * (a0 T.A / T.spacing) := by
    rw [D1_eq_gradU_sub]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add]
    refine (add_le_add (hrem j i).2 (hrem i j).2).trans ?_
    have hX₀ := T.normB_nonneg X
    calc _ = 2 * R * T.normB X ^ 2 * (a0 T.A / T.spacing) := by ring
      _ ≤ 2 * R * (2 * ρ) * (a0 T.A / T.spacing) := by
        have hX₂ : T.normB X ^ 2 ≤ 2 * ρ :=
          (pow_le_of_le_one hX₀ hX₁ two_ne_zero).trans
            (hsize.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) zero_le_two))
        gcongr
      _ = _ := by ring
  let Q : Form2 N (SequenceAverages.N0 T.shift.fine) →ₗ[ℂ] Form2 N (SequenceAverages.N0 T.A) :=
    firstQ2 (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
  let kB := curv (aC T.shift.fine) hG (T.famB.movedConfig Yc σ s T.quadB A') -
    curv (aC T.shift.fine) hG T.quadB.U
  let kA := curv (aC T.A) hG (T.famA.movedConfig Yc σ s T.quadA (T.shiftedArgument Yc σ s A')) -
    curv (aC T.A) hG T.quadA.U
  let L := D1 (aC T.shift.fine) T.quadB.U A'
  change T.spacing ^ 2 * ‖(Q (kB - L) -
    (kA - D1 (aC T.A) T.quadA.U (T.shiftedArgument Yc σ s A'))) i j x - _‖ ≤ _
  rw [map_sub, shiftedArgument, D1_sub]
  simp only [Pi.sub_apply, D1_add]
  calc
    _ = T.spacing ^ 2 * ‖(Q kB i j x - kA i j x) +
      (D1 (aC T.A) T.quadA.U (T.shift.fieldMap T.quadB.U A') i j x - Q L i j x) +
      D1 (aC T.A) T.quadA.U (T.firstRemainderB Yc σ s A') i j x‖ := by
        congr 2
        abel
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) (sq_nonneg _)).trans ?_
      rw [mul_add, mul_add]
      have hρ₂ := pow_le_of_le_one (ha.trans hαρ) hρ₁ two_ne_zero
      have hD₂ : D * ρ ^ 2 * (a0 T.A / T.spacing) ≤ D * ρ * (a0 T.A / T.spacing) := by
        gcongr
      exact (add_le_add (add_le_add hK (hD₁.trans hD₂)) hDr).trans_eq (by unfold ρ; ring)

variable (hG) in
/-- **The first entry of the gradient defect** (Supplement `prop:two-run-gradients`,
`eq:two-run-gradient-triple`). Assume linearising numbers and the operator bound of
`lem:two-run-parameter-operators`. There is a skew, complex Lie valued two-form `K` supported in
`Y(σ)` of norm at most `C ε_n (α + ‖A'‖^B)` there. Its divergence agrees with that of
`Q₂ K^B - K^A` at the bonds within `4a₀` of `Z^A(σ)`. -/
theorem exists_curl_defect (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) {D : ℝ}
    (hD : 0 ≤ D) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      T.HasCloseOperators Yc σ s (D * T.ε) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c →
      ∃ K : Form2 N (SequenceAverages.N0 T.A),
        RetainedTripleSetLieSource (S := T.A) (G := G)
          (ParameterFamilies.region T.A T.m T.n Yc σ) (K, 0, 0) ∧
        retainedTripleSetSourceNorm (S := T.A) (ParameterFamilies.region T.A T.m T.n Yc σ)
          T.quadA.U (fun _ ↦ 1) ν.β (K, 0, 0) ≤ C * T.ε * (T.α + T.normB A') ∧
        ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
          Ds2 (aC T.A) T.quadA.U K μ x =
            Ds2 (aC T.A) T.quadA.U ((T.shift.sourceMap T.quadB.U
              (T.gradientSourceB Yc σ s A')).1 - (T.gradientSourceA Yc σ s A').1) μ x := by
  obtain ⟨c₁, hc₁, M, hM, H₁⟩ := exists_normA_shiftError_sub_firstRemainder_le hG hGc hν hD
  obtain ⟨c₂, hc₂, _, _, H₂⟩ := exists_layerNorm_lineariseB_le_and_normB_unshift_le hG hν
  obtain ⟨c₃, hc₃, H₃⟩ := exists_unshiftB_mem_lie_and_shiftedLinearise_mem_lie hG hGc hν
  obtain ⟨c₄, hc₄, B, hB, H₄⟩ := exists_curl_remainder_le hG ν hGc
  obtain ⟨c₅, hc₅, _, _, H₅⟩ := exists_hasShiftedBounds hG hGc hν
  have hθ := averageThreshold_pos G hGc ν.L
  refine ⟨min (min (min c₁ c₂) (min c₃ c₄))
    (min c₅ (min (averageThreshold G hGc ν.L) 1)), by positivity,
    3 * ((2 + 12 * (ν.L : ℝ) ^ 2) * M + 3 * B), by positivity, ?_⟩
  intro T hT Yc σ s hs him hclose A' hA' hle
  simp only [le_min_iff] at hT hle
  obtain ⟨⟨⟨ht₁, -⟩, ht₃, ht₄⟩, -, htθ, -⟩ := hT
  obtain ⟨⟨⟨hr₁, hr₂⟩, hr₃, hr₄⟩, hr₅, -, hr_one⟩ := hle
  have hA (μ x) := G.lie_subset_lieC (hA' μ x)
  obtain ⟨hE, -, heq⟩ := H₁ T ht₁ Yc σ s hs hclose A' hA hr₁
  have hsize := (H₂ T Yc σ s hs A' hA hr₂).2
  have hX := (H₃ T ht₃ Yc σ s hs him A' hA' hr₃).1
  have hrem := H₄ T ht₄ Yc σ s hs A' hr₄ hX hsize heq
  have hP : T.HasSmallPlaquettes hGc := T.hasSmallPlaquettes_of_α_le htθ
  have hb := H₅ T hP Yc σ s hs A' hA
    ((T.landauValueNorm_le_normB A').trans hr₅)
  have ht := T.spacing_pos
  have hr := T.normB_nonneg A'
  have hα := T.α_nonneg
  have hU (x) (hx : ∃ p ∈ T.zA Yc σ, dist (T.A.ef x) p ≤ 3 * T.spacing) :
      ∀ μ, T.quadA.U μ x ∈ G.carrier := by
    obtain ⟨p, hp, hd⟩ := hx
    obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
    exact fun μ ↦ hP.quadA_mem_carrier_of_boxR μ y
      (hs.boxR_subset_of_dist_zB (T.zA_subset_zB hs hp) (y := y) (by linarith) μ)
  have hreg : T.normA (T.shiftError Yc σ s A' - T.firstRemainderB Yc σ s A') ≤
      M * (T.α + T.normB A') * T.ε := by
    have hr' : T.normB A' ^ 2 ≤ T.α + T.normB A' := by
      rw [sq]
      exact (mul_le_of_le_one_right hr hr_one).trans (le_add_of_nonneg_left hα)
    rw [mul_right_comm]
    exact hE.trans (mul_le_mul_of_nonneg_left hr' (mul_nonneg hM T.ε_pos.le))
  obtain ⟨K, hK, hnorm, hagree⟩ := exists_curl_cutoff (T := T) (Yc := Yc) (σ := σ)
    (F := (T.shift.sourceMap T.quadB.U (T.gradientSourceB Yc σ s A')).1 -
      (T.gradientSourceA Yc σ s A').1)
    (B := B * (T.α + T.normB A')) (M := M * (T.α + T.normB A'))
    (by positivity) (by positivity) hreg hU (by
      rintro x ⟨p, hp, hd⟩ i j
      have hx' := T.isFullA.mem_enlargement_of_dist hp (hd.trans (by
        have h : T.spacing ≤ sp T.A.L T.A.k (T.n + 1) := T.A.sp_mono (Nat.le_succ _)
        linarith))
      exact and_assoc.mp ⟨curl_defect_mem_and_swap hA hb.argument_mem hx'
        (hU x ⟨p, hp, by linarith⟩) i j,
        hrem x ⟨p, T.zA_subset_zB hs hp, hd⟩ i j⟩)
  exact ⟨K, hK, hnorm.trans_eq (by ring), hagree⟩

end CoreLean.WilsonLoop.TwoRunStep
