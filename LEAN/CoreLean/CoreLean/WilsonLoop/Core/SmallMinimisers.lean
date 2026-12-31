module

public import CoreLean.WilsonLoop.Core.DerivedFamily
public import CoreLean.MinSums6
public import CoreLean.NearDerivIIIPair
public import CoreLean.StepPath
public import CoreLean.PairSpaceGauge

/-!
# The minimal configurations for small data as arguments of the class

Core (`BALABAN_CORE.tex`), `thm:collected-step`, `lem:minimal-sums`(i), (ii), `prop:pairs-machinery`(ii), (iii). In a setting whose domains are the
torus the old terms on the pairs of the constructions are read at the minimal configurations `W` for small real data `e^{iB}`. These are roots
of the first form; the class of the roots is a parameter, and `HasSmallMinimisers` states that it contains them.

* `smallMin_exp`: `W = (e^{ia₀H})^w` with a form `H` with values in `𝔤` which is as small as we want for small data.
* `layerGauges_exp`, `smallMin_layerGauges`: `W` satisfies (E2) with a given radius for small data, with the gauge `w⁻¹` and the form `H` on every cube.
* `smallMin_mem_arg`: **`W` is an argument of the class at every scale at which it is a representative over itself.**
-/

@[expose] public section

open Set Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField MultiscaleAverages WalkLocal

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The minimal configurations for small real data are transforms of `e^{ia₀H}`** with a small form `H` with values in `𝔤`. -/
theorem smallMin_exp (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ S.k)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W : Config N (SequenceAverages.N0 S), SmallMin hG S Q.P.aV0 j hj ε W →
      ∃ (H : Form1 N (SequenceAverages.N0 S)) (w : Site (SequenceAverages.N0 S) → GLN), (∀ μ x, H μ x ∈ G.lie) ∧ (∀ μ x, ‖H μ x‖ ≤ η) ∧
        (∀ x, w x ∈ G.carrier) ∧ W = (expMul (aC S) H (fun _ _ => 1)).gauge w := by
  obtain ⟨r₃, hr₃, hOrb⟩ := zone_minimal_orbit G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c⟩ := zone_chart_univ hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj
  have hC := zoneLinC_pos R₀ P₀
  have hs : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
  have hy : 0 < min (min r₃ (sp S.L S.k j * η / zoneLinC R₀ P₀)) (Q.P.C_d * cubeEps S Q) := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos
    unfold cubeEps; positivity
  have haV0 : 0 ≤ Q.P.aV0 := by
    have e : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
    rw [e]; exact hP₀.2.2.2.1.le
  refine ⟨_, half_pos hy, fun W ⟨B, hB, hBn, hW⟩ => ?_⟩
  let B' : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG := fun cb => ⟨B (zoneFullBond S Q hj cb), GaugeGroup.lie_subset_lieC (hB _)⟩
  have hB' : ‖B'‖ < min (min r₃ (sp S.L S.k j * η / zoneLinC R₀ P₀)) (Q.P.C_d * cubeEps S Q) :=
    ((pi_norm_le_iff_of_nonneg (half_pos hy).le).2 fun cb => hBn _).trans_lt (half_lt_self hy)
  have h1 : ‖B'‖ < Q.P.C_d * cubeEps S Q := hB'.trans_le (min_le_right _ _)
  have h2 : ‖B'‖ ≤ r₃ := hB'.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h3 : zoneLinC R₀ P₀ * ‖B'‖ ≤ sp S.L S.k j * η :=
    (le_div_iff₀' hC).1 (hB'.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hdata : (fun c => expU (Complex.I • B c)) =
      fun c' => retainedBackgroundMovedData (zoneV0 S Q univ j hj) (dataL hG _ B') ((zoneFullBond S Q hj).symm c') := funext fun c' => by
    simp only [retainedBackgroundMovedData, zoneV0_one, Pi.one_apply, mul_one, dataL_apply]
    show _ = expU (Complex.I • B (zoneFullBond S Q hj ((zoneFullBond S Q hj).symm c')))
    rw [Equiv.apply_symm_apply]
  rw [hdata] at hW
  obtain ⟨w, hw, hWw⟩ := hOrb S Q hSL hSame hϱ hM hj1 hj c (dataL hG _ B') (fun cb => by rw [dataL_apply]; exact hB _)
    (by rw [norm_dataL]; exact h2) (by rw [norm_dataL]; exact h1) W (zone_of_minimalField_full S Q hj haV0 hW)
  have hFB := zone_field_linear G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hj1 hj c B' h1 univ
  refine ⟨liftForm hG (zoneHK c B'), w, zoneHK_mem_lie c h1 fun cb => hB _, fun μ x => ?_, hw, ?_⟩
  · have h4 := mul_le_mul_of_nonneg_left (norm_le_sup1On S (X := univ) (liftForm hG (zoneHK c B')) (ρ := μ) (y := x) ⟨mem_univ _, mem_univ _⟩) hs.le
    exact le_of_mul_le_mul_left (h4.trans (hFB.sup.trans h3)) hs
  · rw [hWw]
    exact congrArg (fun V : Config N (SequenceAverages.N0 S) => V.gauge w) (zoneE_eq c h1)

variable {S : SeqDom} {G : GaugeGroup N}

/-- **(E2) for a transform of `e^{ia₀H}`** with a small form `H`, for the sequence of the torus and every radius `r > 0`. -/
theorem layerGauges_exp {H : Form1 N (SequenceAverages.N0 S)} {w : Site (SequenceAverages.N0 S) → GLN} (hH : ∀ μ x, H μ x ∈ G.lie) {η : ℝ}
    (hη : ∀ μ x, ‖H μ x‖ ≤ η) (hw : ∀ x, w x ∈ G.carrier) {Br r : ℝ} {j : ℕ} (hBr : 0 < Br * r)
    (h1 : sp S.L S.k j ^ 2 * η ≤ a0 S * (Br * r)) (h2 : sp S.L S.k j ^ 3 * (2 * η) ≤ a0 S ^ 2 * (Br * r)) (Ω : ℕ → Set (Tor (ellT S.L S.mT)))
    (X : Set (Tor (ellT S.L S.mT))) : LayerGauges S G Br Ω j X (fun _ => r) ((expMul (aC S) H (fun _ _ => 1)).gauge w) := by
  have ha := a0_pos S
  have key : ∀ i ≤ j, ∀ (B : CoverBox) (D : Set (Fin 4 → ℤ)), D ⊆ B.sites →
      HasGaugeOn G (a0 S) ((expMul (aC S) H (fun _ _ => 1)).gauge w) D (sp S.L S.k i) (B.side * a0 S / sp S.L S.k i * Br * r) := by
    intro i hi B D hD
    have hsi : 0 < sp S.L S.k i := Lattices.sp_pos S.Lpos i
    have hsj : sp S.L S.k i ≤ sp S.L S.k j := sp_mono S hi
    have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0)
    have hside : ∀ z ∈ D, (1 : ℝ) ≤ B.side := fun z hz => by
      have h := hD hz 0
      have h3 : B.len 0 ≤ B.side := Finset.le_sup (f := B.len) (Finset.mem_univ 0)
      have h4 : 1 ≤ B.len 0 := by omega
      exact_mod_cast h4.trans h3
    have hbd : ∀ {t : ℝ} (z) (_ : z ∈ D), sp S.L S.k i * t ≤ a0 S * (Br * r) → t ≤ B.side * a0 S / sp S.L S.k i * Br * r := fun {t} z hz ht => by
      have h3 : B.side * a0 S / sp S.L S.k i * Br * r = B.side * (a0 S * (Br * r)) / sp S.L S.k i := by ring
      rw [h3, le_div_iff₀' hsi]
      exact ht.trans (le_mul_of_one_le_left (mul_pos ha hBr).le (hside z hz))
    refine ⟨fun z => ⟨(w (ofs 0 z))⁻¹, G.carrier.inv_mem (hw _)⟩, fun μ z => H μ (ofs 0 z), fun μ z hz _ => ⟨hH _ _, ?_, hbd z hz ?_⟩,
      fun μ ν z hz _ _ _ => hbd z hz ?_⟩
    · show (w (ofs 0 z))⁻¹ * (w (ofs 0 z) * (expU ((Complex.I * aC S) • H μ (ofs 0 z)) * 1) * (w (ofs 0 z + CoreLean.unit _ μ))⁻¹) *
        ((w (ofs 0 (z + Pi.single μ 1)))⁻¹)⁻¹ = _
      have e : ∀ a b c : GLN, a⁻¹ * (a * b * c⁻¹) * c⁻¹⁻¹ = b := fun a b c => by group
      rw [ofs_add_single_one, mul_one]
      exact e _ _ _
    · calc sp S.L S.k i * (sp S.L S.k i * ‖H μ (ofs 0 z)‖) = sp S.L S.k i ^ 2 * ‖H μ (ofs 0 z)‖ := by ring
        _ ≤ sp S.L S.k j ^ 2 * η := mul_le_mul (pow_le_pow_left₀ hsi.le hsj 2) (hη _ _) (norm_nonneg _) (by positivity)
        _ ≤ _ := h1
    · have h3 : ‖((a0 S : ℝ) : ℂ)⁻¹ • (H ν (ofs 0 (z + Pi.single μ 1)) - H ν (ofs 0 z))‖ ≤ (a0 S)⁻¹ * (2 * η) := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ((add_le_add (hη _ _) (hη _ _)).trans_eq (two_mul η).symm)) (inv_nonneg.2 ha.le)
      calc sp S.L S.k i * (sp S.L S.k i ^ 2 * ‖((a0 S : ℝ) : ℂ)⁻¹ • (H ν (ofs 0 (z + Pi.single μ 1)) - H ν (ofs 0 z))‖)
          = sp S.L S.k i ^ 3 * ‖((a0 S : ℝ) : ℂ)⁻¹ • (H ν (ofs 0 (z + Pi.single μ 1)) - H ν (ofs 0 z))‖ := by ring
        _ ≤ sp S.L S.k j ^ 3 * ((a0 S)⁻¹ * (2 * η)) := mul_le_mul (pow_le_pow_left₀ hsi.le hsj 3) h3 (norm_nonneg _) (pow_pos (hsi.trans_le hsj) 3).le
        _ = (a0 S)⁻¹ * (sp S.L S.k j ^ 3 * (2 * η)) := by ring
        _ ≤ (a0 S)⁻¹ * (a0 S ^ 2 * (Br * r)) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 ha.le)
        _ = a0 S * (Br * r) := by rw [sq, mul_assoc, inv_mul_cancel_left₀ ha.ne']
  exact ⟨fun i hi B _ => key i hi.le B _ fun z hz => hz.1, fun B _ _ => key j le_rfl B _ fun z hz => hz.1⟩

/-- **(E2) for the minimal configurations for small real data**, at every scale `i ⩽ j`. -/
theorem smallMin_layerGauges (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ S.k)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ W : Config N (SequenceAverages.N0 S), SmallMin hG S Q.P.aV0 j hj ε W → ∀ i ≤ j, ∀ Ω X,
      LayerGauges S G Q.Br Ω i X (fun _ => r) W := by
  have hBr : 0 < Q.Br * r := mul_pos (zero_lt_one.trans_le Q.one_le_Br) hr
  have ha := a0_pos S
  have hs : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
  obtain ⟨η, hη, h1, h2⟩ : ∃ η : ℝ, 0 < η ∧ sp S.L S.k j ^ 2 * η ≤ a0 S * (Q.Br * r) ∧ sp S.L S.k j ^ 3 * (2 * η) ≤ a0 S ^ 2 * (Q.Br * r) := by
    refine ⟨min (a0 S * (Q.Br * r) / sp S.L S.k j ^ 2) (a0 S ^ 2 * (Q.Br * r) / sp S.L S.k j ^ 3 / 2), by positivity,
      (le_div_iff₀' (by positivity)).1 (min_le_left _ _), (le_div_iff₀' (by positivity)).1 ?_⟩
    linarith only [min_le_right (a0 S * (Q.Br * r) / sp S.L S.k j ^ 2) (a0 S ^ 2 * (Q.Br * r) / sp S.L S.k j ^ 3 / 2)]
  obtain ⟨ε, hε, H⟩ := smallMin_exp G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hj1 hj hη
  refine ⟨ε, hε, fun W hW i hi Ω X => ?_⟩
  obtain ⟨A, w, hA, hAη, hw, rfl⟩ := H W hW
  have hsi : 0 < sp S.L S.k i := Lattices.sp_pos S.Lpos i
  have hsj : sp S.L S.k i ≤ sp S.L S.k j := sp_mono S hi
  exact layerGauges_exp hA hAη hw hBr ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsi.le hsj 2) hη.le).trans h1)
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsi.le hsj 3) (by positivity)).trans h2) Ω X

/-- **The roots contain the minimal configurations for small real data** at the scale `m`, with their own currents and themselves as the gauge fields, on
the torus (the roots of the first form of a label whose domains are the torus). -/
def HasSmallMinimisers {hG : G.LieInput} (Q : PairSetting hG S) (𝓡₀ : Set (Root S N)) (m : ℕ) (hm : m ≤ S.k) (ε : ℝ) : Prop :=
  ∀ W : Config N (SequenceAverages.N0 S), SmallMin hG S Q.P.aV0 m hm ε W → ∃ rt ∈ 𝓡₀, rt.P = ⟨m, fun _ => univ, univ, W, current (aC S) hG W, W⟩ ∧ rt.W = W

variable {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c : ℝ} {𝓡 𝓡₀ : Set (Root S N)} {m : ℕ} {α₀ α₁ : ℝ}

/-- A larger class of roots contains them as well. -/
theorem HasSmallMinimisers.mono {hm : m ≤ S.k} {ε : ℝ} (h : HasSmallMinimisers Q 𝓡₀ m hm ε) (h𝓡 : ∀ r ∈ 𝓡₀, r ∈ 𝓡) : HasSmallMinimisers Q 𝓡 m hm ε :=
  fun W hW => (h W hW).imp fun _ h => ⟨h𝓡 _ h.1, h.2⟩

/-- **The minimal configurations for small real data are arguments of the class** at the scales `j ⩽ m` at which they are representatives over
themselves. -/
theorem smallMin_mem_baseArgs (hComplex : G.carrier ≤ G.complexified) {hm : m ≤ S.k} {ε : ℝ} (h𝓡 : HasSmallMinimisers Q {r | r ∈ 𝓡₀ ∧ IsLayerRegular hG S ρ.Kreg (fun i => 1 / 16 * ρ.reg i) r.P} m hm ε)
    {W : Config N (SequenceAverages.N0 S)} (hW : SmallMin hG S Q.P.aV0 m hm ε W) {j : ℕ} (hj : j ≤ m) (hn : IsDerivedNumbers S N ρ r₀ r₁ c j α₀ α₁)
    {X : Set (Tor (ellT S.L S.mT))} (hE2 : LayerGauges S G Q.Br (fun _ => univ) j X (fun _ => ρ.θ * r₀) W) {A' : XBonds S X → Mat}
    (hrep : PairSpaceRep Q j X α₀ α₁ α₀ (currentPair S hG X W) (restrictSupport S (fineSet S X) W) A') :
    (currentPair S hG X W, restrictSupport S (fineSet S X) W) ∈ baseArgs Q ρ r₀ r₁ c 𝓡 𝓡₀ j X := by
  have hWG : ∀ μ x, W μ x ∈ G.carrier := hW.elim fun B' h => h.2.2.1.1
  obtain ⟨rt, ⟨hrt, hreg⟩, hP, hrW⟩ := h𝓡 W hW
  have hPb : rt.P.Ub = W := by rw [hP]
  have hPJ : rt.P.J = current (aC S) hG W := by rw [hP]
  have hPU : rt.P.U = W := by rw [hP]
  have hb : IsBelow rt.P j (fun _ => univ) X := by
    rw [hP]
    exact ⟨hj, rfl, fun _ _ => subset_rfl, fun _ _ => subset_rfl, subset_univ X⟩
  have hR1 : rt.P.restrict j (fun _ => univ) X = ⟨j, fun _ => univ, X, W, current (aC S) hG W, W⟩ := by rw [hP]; rfl
  have h := isMoveBase_of_root (𝓡 := 𝓡) hComplex hn hrt hb (by rw [hR1]; exact fun _ _ _ _ => mem_univ _)
    (by rw [hR1]; exact ⟨rfl, fun _ _ _ _ _ _ => mem_univ _⟩) (by rw [hPU]; exact hWG) (hPb.trans hPU.symm) (hrW.trans hPU.symm)
    (fun μ x => by rw [hPJ]; exact current_mem_lie hG (a0 S) hWG μ x) hreg
    (by rw [hPU]; exact hE2) (by rw [hPb, hPJ, hPU]; exact hrep)
  have h2 := mem_baseArgs (Q := Q) (ρ := ρ) (r₀ := r₀) (r₁ := r₁) (c := c) (𝓡 := 𝓡) (𝓡₀ := 𝓡₀) (m := j) (X := X) (.inl h)
  have e1 : (rt.P.restrict j (fun _ => univ) X).Ub = W := hPb
  have e2 : (rt.P.restrict j (fun _ => univ) X).J = current (aC S) hG W := hPJ
  have e3 : (rt.P.restrict j (fun _ => univ) X).U = W := hPU
  rw [e1, e2, e3] at h2
  exact h2

end CoreLean.WilsonLoop

end
