import CoreLean.RetainedSchauderSource
import CoreLean.PropagatorsCorComplete
import CoreLean.SolutionHolder

/-! The cutoff and uniform constants in the physical scalar Schauder proposition. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators
  Transports WalkBridge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "K[" y "]" => (S.L ^ S.toDomSeq.sc (y : Bp S).1)
local notation "spacing[" y "]" => (a0 S * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- Multiplication by the cutoff only tests pairs in the interior region. -/
theorem retained_schauder_cutoff (V : Config N (SequenceAverages.N0 S)) (y : Bp S)
    {β Z₀ Zβ C T : ℝ} (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) (g : Scalars)
    (hg : ∀ x, Blocks.dinf x y.1 ≤ 2 * K[y] - 1 → ‖g x‖ ≤ T)
    (hDiff : ∀ (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.dinf x y.1 ≤ 2 * K[y] - 1 → Blocks.dinf x' y.1 ≤ 2 * K[y] - 1 →
      Blocks.d1 x x' ≤ K[y] → IsShortest x x' γ →
      ‖Ad (V.hol γ) (g x') - g x‖ ≤ C * ((Blocks.d1 x x' : ℝ) / aB S y) ^ β) :
    holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) => hmulL ζ g) ≤ Z₀ * C + Zβ * T := by
  have hB : 0 ≤ Z₀ * C + Zβ * T := add_nonneg (mul_nonneg hZ₀ hC) (mul_nonneg hZβ hT)
  have hK := pow_pos S.Lpos (S.toDomSeq.sc y.1)
  refine (holderNorm_le_iff hB).2 fun _ x x' γ hne hd hp => ?_
  rw [term_le_iff hne S.Lpos]
  let τ := ((Blocks.d1 x x' : ℝ) / aB S y) ^ β
  have ht : 0 ≤ τ := Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _
  by_cases hzero : ζ x = 0 ∧ ζ x' = 0
  · change ‖Ad (V.hol γ) ((ζ x' : ℂ) • g x') - (ζ x : ℂ) • g x‖ ≤ τ * (Z₀ * C + Zβ * T)
    simp only [hzero.1, hzero.2, Complex.ofReal_zero, zero_smul, Ad, Matrix.mul_zero,
      Matrix.zero_mul, sub_zero, norm_zero]
    exact mul_nonneg ht hB
  have hxx : Blocks.dinf x x' ≤ K[y] := (Blocks.dinf_le_d1 x x').trans hd
  have hPair : Blocks.dinf x y.1 ≤ 2 * K[y] - 1 ∧
      Blocks.dinf x' y.1 ≤ 2 * K[y] - 1 := by
    by_cases h : ζ x = 0
    · have hx' : Blocks.dinf x' y.1 < K[y] :=
        lt_of_not_ge fun hd' => hzero ⟨h, hζ.supported x' hd'⟩
      have hh := Blocks.dinf_triangle x x' y.1
      constructor <;> omega
    · have hx : Blocks.dinf x y.1 < K[y] := lt_of_not_ge fun hd' => h (hζ.supported x hd')
      have hh := Blocks.dinf_triangle x' x y.1
      rw [Blocks.dinf_comm x' x] at hh
      constructor <;> omega
  change ‖Ad (V.hol γ) ((ζ x' : ℂ) • g x') - (ζ x : ℂ) • g x‖ ≤ τ * (Z₀ * C + Zβ * T)
  have e : Ad (V.hol γ) ((ζ x' : ℂ) • g x') - (ζ x : ℂ) • g x =
      (ζ x' : ℂ) • (Ad (V.hol γ) (g x') - g x) + ((ζ x' - ζ x : ℝ) : ℂ) • g x := by
    rw [Ad_smul]
    push_cast
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ Z₀ * (C * τ) + (Zβ * τ) * T := add_le_add
      (mul_le_mul (hζ.norm_le x') (hDiff x x' γ hPair.1 hPair.2 hd hp) (norm_nonneg _) hZ₀)
      (mul_le_mul (hζ.modulus x x' hd) (hg x hPair.1) (norm_nonneg _) (mul_nonneg hZβ ht))
    _ = _ := by ring

/-- One choice of Schauder coefficient depending only on the fixed propagator parameters. -/
def retainedSchauderConstant (L : ℕ) (r β qQ B₀ B'₀ : ℝ) : ℝ :=
  (InteriorSchauder.CI β * (1 + qQ * (L : ℝ) ^ 2 + 3 * L) + 1) *
    (2 * retainedSchauderInputConstant L r B₀ B'₀)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4400000 in
-- Assemble the local gauge, exact equation, quantitative inputs, and cutoff estimate.
/-- The physical scalar Schauder estimate at a configuration for which
the concrete propagator bounds and reference transport comparison hold. -/
theorem retained_schauder_of_physical_bounds [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r β qQ B₀ Bβ B'₀ B'β : ℝ}
    (hP : ScalarPhysicalPropagatorClaims hG ΩD U V r β β B₀ Bβ B'₀ B'β)
    (hInv : RetainedPropagatorInvertible hG ΩD V)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (hr : 0 ≤ r) (hβ : 0 < β) (hβ₁ : β < 1) (hqQ : 0 ≤ qQ)
    (hB₀ : 0 ≤ B₀) (hB'₀ : 0 ≤ B'₀) (hRM : 4 * (S.L : ℝ) ^ 2 ≤ RMS)
    (hTorus : 16 ≤ ellT S.L S.mT)
    (hRef : ∀ (p : Bp S) (f : Scalars), (∀ z ∉ block[p], f z = 0) →
      holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) => f) ≤
        holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) => f) + ‖f‖) :
    RetainedSchauderClaims hG ΩD V r β qQ (retainedSchauderConstant S.L r β qQ B₀ B'₀) := by
  classical
  intro y p hDomain hGauge hConstraint ζ Z₀ Zβ hZ₀ hZβ hζ f hf hSupp μ ν G' v
  obtain ⟨u, A, hu, _, hChart, hdA⟩ := hGauge
  let V' := V.gauge u
  let f' := AdF0 u f
  let v' := AdF0 u v
  let ρ := -AdF0 u (constraintOp0 S (fun _ => True) logM V 1 v)
  let W := retainedSchauderInputConstant S.L r B₀ B'₀
  let θ := Real.exp (-(r * dB S y p))
  let H := holderNorm S.L (S.toDomSeq.sc p.1) V β (fun (_ : Unit) => f)
  let Λ := H + ‖f‖
  let T := 2 * W * θ * Λ
  let q := qQ * (S.L : ℝ) ^ 2
  let C := InteriorSchauder.CI β * (1 + q + 3 * S.L)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hW₀ : 0 ≤ W := (Real.exp_pos _).le.trans
    (le_mul_of_one_le_right (Real.exp_pos _).le (le_max_left _ _))
  have hH : 0 ≤ H := holderNorm_nonneg
  have hΛ : 0 ≤ Λ := add_nonneg hH (norm_nonneg _)
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hW₀) (Real.exp_pos _).le) hΛ
  have hq : 0 ≤ q := mul_nonneg hqQ (sq_nonneg _)
  have hC : 0 ≤ C := mul_nonneg (InteriorSchauder.CI_nonneg hβ hβ₁) (by positivity)
  have hUnit (x : Fine) := G.unitary _ (hu x)
  have hA (i : Fin 4) (x : Fine) (hx : x ∈ schauderCube y 4)
      (hx' : x + unit _ i ∈ schauderCube y 4) :
      spacing[y] * ‖A i x‖ ≤ 1 / 32 ∧ V' i x = expU (Complex.I • ((a0 S : ℂ) • A i x)) :=
    (hChart i x hx hx').2
  have hInn (x : Fine) (hx : x ∈ schauderCube y 4) : x ∈ schauderCube y (4 + S.L) :=
    hx.trans (Nat.mul_le_mul_right _ (by omega))
  have hBoth := retained_schauder_cube_input hG hP hr hB₀ hB'₀ hRM y p f hf hSupp μ
  have hRef' :
      holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) => f) + ‖f‖ ≤ 2 * Λ := by
    have h := hRef p f hSupp
    dsimp only [Λ, H]
    linarith only [h, hH]
  have hInput (x : Fine) (hx : x ∈ schauderCube y (4 + S.L)) :
      ‖v x‖ ≤ T * spacing[y] ∧ ∀ i, ‖Dfw (a0 S : ℂ) V i v x‖ ≤ T := by
    have h := hBoth x hx
    have hθ : 0 ≤ θ := (Real.exp_pos _).le
    have ht := mul_le_mul_of_nonneg_left hRef' (mul_nonneg hW₀ hθ)
    have ht' : W * θ * (holderNorm S.L (S.toDomSeq.sc p.1) U β (fun (_ : Unit) => f) + ‖f‖) ≤ T :=
      ht.trans_eq (by dsimp only [T]; ring)
    refine ⟨h.1.trans (mul_le_mul_of_nonneg_right ht' (mul_pos (a0_pos S) (aB_pos S y)).le), ?_⟩
    intro i
    have hGrad := h.2 true i
    rw [physicalScalarDifference_apply] at hGrad
    exact hGrad.trans ht'
  have hEq (x : Fine) (hx : x ∈ schauderCube y 4) :
      Lap (a0 S : ℂ) V' v' x = Dbw (a0 S : ℂ) V' μ f' x + ρ x := by
    simpa only [ρ, Pi.neg_apply, sub_eq_add_neg] using
      retained_schauder_gauged_equation hG V hInv hV hW u μ f hf x (hDomain (hInn x hx))
  have hv (x : Fine) (hx : x ∈ schauderCube y 4) : ‖v' x‖ ≤ T * spacing[y] := by
    rw [show v' x = Ad (u x) (v x) from rfl, SupportCont.opNorm_Ad_unitary (hUnit x)]
    exact (hInput x (hInn x hx)).1
  have hdv (i : Fin 4) (x : Fine) (hx : x ∈ schauderCube y (4 + S.L)) :
      ‖Dfw (a0 S : ℂ) V' i v' x‖ ≤ T := by
    rw [Dfw_gauge, AdF0, SupportCont.opNorm_Ad_unitary (hUnit x)]
    exact (hInput x hx).2 i
  have hρ (x : Fine) (hx : x ∈ schauderCube y 4) : ‖ρ x‖ ≤ q * T / spacing[y] := by
    change ‖-Ad (u x) (constraintOp0 S (fun _ => True) logM V 1 v x)‖ ≤ _
    rw [norm_neg, SupportCont.opNorm_Ad_unitary (hUnit x)]
    exact retained_schauder_cube_constraint V hqQ hT hRM y hConstraint v
      (fun z hz => (hInput z hz).1) x hx
  have hfVal (x : Fine) : ‖f' x‖ = ‖f x‖ := SupportCont.opNorm_Ad_unitary (hUnit x) _
  have hfNorm : ‖f'‖ = ‖f‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun x => (hfVal x).le.trans (norm_le_pi_norm f x))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg f')).2 fun x => (hfVal x).ge.trans (norm_le_pi_norm f' x))
  have hfHolder :
      holderNorm S.L (S.toDomSeq.sc p.1) V' β (fun (_ : Unit) => f') = H :=
    holderNorm_gauge_unitary _ _ V u hUnit β (fun (_ : Unit) => f)
  have hNear (x : Fine) (hx : x ∈ schauderCube y 4) (hf' : f' x ≠ 0) :
      aB S y ≤ S.L * aB S p ∧ Λ ≤ T := by
    have hxP : x ∈ block[p] := by
      by_contra hh
      apply hf'
      change Ad (u x) (f x) = 0
      rw [hSupp x hh]
      simp [Ad]
    obtain ⟨hScale, hDist⟩ := retained_schauder_source_near hRM y p x hx hxP
    have hWθ : 1 ≤ W * θ := by
      calc
        _ ≤ Real.exp (r * (4 * (S.L : ℝ) * (4 + 2 * S.L))) * θ := by
          dsimp only [θ]
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith only [mul_le_mul_of_nonneg_left hDist hr])
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (Real.exp_pos _).le (le_max_left _ _)) (Real.exp_pos _).le
    have h := mul_le_mul_of_nonneg_right hWθ hΛ
    refine ⟨hScale, ?_⟩
    dsimp only [T]
    linarith only [h, hΛ]
  have h3L : (1 : ℝ) ≤ 3 * S.L := by linarith
  have hfLocal (x : Fine) (hx : x ∈ schauderCube y 4) : ‖f' x‖ ≤ 3 * S.L * T := by
    by_cases he : f' x = 0
    · rw [he, norm_zero]
      exact mul_nonneg (by positivity) hT
    have h := (norm_le_pi_norm f x).trans ((le_add_of_nonneg_left hH).trans (hNear x hx he).2)
    rw [hfVal]
    exact h.trans (le_mul_of_one_le_left hT h3L)
  have hmod (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S)))
      (hx : x ∈ schauderCube y 4) (hx' : x' ∈ schauderCube y 4)
      (hd : Blocks.d1 x x' ≤ K[y]) (hγ : IsShortest x x' γ) :
      ‖Ad (V'.hol γ) (f' x') - f' x‖ ≤ 3 * S.L * T * ((Blocks.d1 x x' : ℝ) / aB S y)^β := by
    by_cases hz : f' x = 0 ∧ f' x' = 0
    · rw [hz.1, hz.2, sub_zero]
      simp only [Ad, Matrix.mul_zero, Matrix.zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hT)
        (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _)
    obtain ⟨hScale, hT'⟩ : aB S y ≤ S.L * aB S p ∧ Λ ≤ T := by
      by_cases he : f' x = 0
      · exact hNear x' hx' (fun hh => hz ⟨he, hh⟩)
      · exact hNear x hx he
    have h := retained_schauder_source_modulus V' A y p hTorus hβ hβ₁.le hA hScale f'
      x x' γ hx hx' hd hγ
    rw [hfNorm, hfHolder] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hT' (by positivity))
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _))
  have hSmallCube (x : Fine) (hx : Blocks.dinf x y.1 ≤ 2 * K[y] - 1) :
      x ∈ schauderCube y (4 + S.L) := by
    change Blocks.dinf x y.1 ≤ (4 + S.L) * K[y]
    rw [add_mul]
    omega
  have hCut := retained_schauder_cutoff V' y hZ₀ hZβ (mul_nonneg hC hT) hT ζ hζ
    (Dfw (a0 S : ℂ) V' ν v') (fun x hx => hdv ν x (hSmallCube x hx)) (by
      intro x x' γ hx hx' hd hp
      have hh := retained_schauder_interior_on_torus V' A y hTorus hβ hβ₁ hT hq
        (mul_nonneg (by positivity) hT) hA hdA v' f' ρ μ hEq hv
        (fun i x hx _ => hdv i x (hInn x hx)) hρ hfLocal hmod x x' γ hx hx' hd hp ν
      exact hh.trans_eq (by dsimp only [C]; ring))
  have hGaugeOut : (fun (_ : Unit) => hmulL ζ (Dfw (a0 S : ℂ) V' ν v')) =
      (fun (_ : Unit) x => Ad (u x) (hmulL ζ (Dfw (a0 S : ℂ) V ν v) x)) := by
    funext i x
    change (ζ x : ℂ) • Dfw (a0 S : ℂ) (V.gauge u) ν (AdF0 u v) x =
      Ad (u x) ((ζ x : ℂ) • Dfw (a0 S : ℂ) V ν v x)
    rw [Dfw_gauge, AdF0, Ad_smul]
  rw [hGaugeOut, holderNorm_gauge_unitary _ _ V u hUnit β] at hCut
  refine hCut.trans ?_
  calc
    _ = (Z₀ * C + Zβ) * T := by ring
    _ ≤ ((C + 1) * (Zβ + Z₀)) * T := mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_nonneg hC hZβ, hZ₀]) hT
    _ = _ := by dsimp only [retainedSchauderConstant, C, T, θ, Λ, H, q, W]; ring

set_option maxHeartbeats 3000000 in
-- Choose the propagator and transport thresholds once before specializing the configuration.
/-- The retained scalar Schauder proposition, with one constant for both
alternatives of the propagator theorem. -/
theorem retained_schauder_theorem [NeZero N] (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {L : ℕ} (hL : 3 ≤ L) {c₄ : ℝ} (hc₄ : 0 < c₄) :
    RetainedSchauderTheorem hG L c₄ := by
  obtain ⟨m_sf, mW, R₁, hm_sf, hmW, hmSize, hR₁, a, r, B₀, ha, haL, hac, hr, hB₀,
    Bβ, Bmix, hProp⟩ := retained_propagator_theorem G hGc hG hconn L hL hc₄
  obtain ⟨aW, haW, hAvg⟩ := Wf_analyticAt_and_good_of_wide_regular G hGc hconn L hL
  refine ⟨m_sf, mW, R₁, hm_sf, hmW, hmSize, hR₁,
    min a aW, r, lt_min ha haW, (min_le_left _ _).trans haL, (min_le_left _ _).trans hac, hr, ?_⟩
  intro β qQ hβ hβ₁ hqQ
  obtain ⟨_, hB'₀, _, hP⟩ := hProp β β hβ.le hβ₁ hβ hβ₁.le
  have hWpos : 0 < retainedSchauderInputConstant L r B₀ (Bmix β 0) := by
    unfold retainedSchauderInputConstant
    exact mul_pos (Real.exp_pos _) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨retainedSchauderConstant L r β qQ B₀ (Bmix β 0), ?_, ?_⟩
  · unfold retainedSchauderConstant
    have hq : 0 ≤ qQ := by linarith
    have hC := mul_nonneg (InteriorSchauder.CI_nonneg hβ hβ₁)
      (show 0 ≤ 1 + qQ * (L : ℝ) ^ 2 + 3 * L by positivity)
    exact mul_pos (by linarith only [hC]) (mul_pos (by norm_num) hWpos)
  intro S hSL hR hRM hTorus ΩD hWide U α₀ hα₀ hU hReg A hA α₁ hα₁ hCov hSmall hAlt
  have hRM3 : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith only [hRM, hL3, sq_nonneg ((S.L : ℝ) - 3)]
  have hmM : 2 ≤ S.mM := by
    rcases hAlt with ⟨hm, _, _⟩ | ⟨hm, _⟩
    · omega
    · omega
  have hn (l : ℕ) : 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := by
    unfold MultiscaleAverages.nn
    rw [← L_eq S]
    have hL' := L_eq S
    have hm : 2 ≤ S.mT + (S.k - l) := by have := S.mM_le; omega
    have hP := Nat.pow_le_pow_right S.Lpos hm
    have hB : 2 * S.L ≤ S.L ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by have := S.three_le_L; omega)
    exact (show 4 * hS S + 4 ≤ 2 * (2 * S.L) by omega).trans
      (Nat.mul_le_mul_left 2 (hB.trans hP))
  have hR' : 21 * S.L ≤ S.R := by rw [hSL]; omega
  have h := hP S hSL hR ΩD hWide U α₀ hα₀ hU hReg A hA α₁ hα₁ hCov
    (hSmall.trans (min_le_left _ _)) hAlt
  obtain ⟨hV, hVG⟩ := hAvg S hSL hR' hn hWide U α₀ hα₀ hU hReg A hA α₁ hα₁ hCov
    (hSmall.trans (min_le_right _ _))
  have hα : 32 * (S.L : ℝ) * α₁ ≤ 1 := by
    have hαa : α₁ ≤ a := (le_add_of_nonneg_left (mul_nonneg (by positivity) hα₀)).trans
      (hSmall.trans (min_le_left _ _))
    have haS : α₁ ≤ 1 / (32 * (S.L : ℝ)) := hαa.trans (by rwa [hSL])
    have hLpos : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    simpa only [mul_comm α₁ (32 * (S.L : ℝ))] using
      (le_div_iff₀ (mul_pos (by norm_num) hLpos)).1 haS
  rw [← hSL]
  apply retained_schauder_of_physical_bounds hG h.bounds.scalar h.invertible hV
    (fun y hy z _ => ((hVG y hy).2.2 z).1) hr.le hβ hβ₁ (by linarith) hB₀ hB'₀ hRM hTorus
  intro p f hf
  have hSupp (z : Site (SequenceAverages.N0 S))
      (hz : S.L ^ S.toDomSeq.sc p.1 ≤ Blocks.dinf z p.1) : f z = 0 := by
    exact hf z (fun hmem => (not_lt.mpr (by exact_mod_cast hz)) (dinf_lt_of_blk S hmem))
  have hCmp := (retained_walk_holder_compare_truncD S G hWide hRM3 U hU A hα₁ hα
    hCov p hβ₁.le (norm_nonneg f) f (norm_le_pi_norm f) hSupp).2
  have hα12 : 12 * (S.L : ℝ) * α₁ ≤ 1 := by
    nlinarith only [hα, mul_nonneg (Nat.cast_nonneg S.L) hα₁]
  exact hCmp.trans (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg f) hα12))

end

end CoreLean.WalkLocal
