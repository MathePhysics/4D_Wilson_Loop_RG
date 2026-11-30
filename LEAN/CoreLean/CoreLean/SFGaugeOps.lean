/-
`thm:small-field`(i) and (ii) at the transforms `𝐔^u` of the configuration by the gauge transformations `u` of
`T^{(0)}` with values in `G` (the last sentence of `thm:small-field`). (i) The compressed kernels of `Δ'_𝖺`,
`Q'G'²Q'^*`, `Δ_𝖺` at `𝐔^u` are the conjugates of those at `𝐔` by `Ad_u` (`ckern_conj_isUnit`, with `cov1_sfL`,
`cov2_sfL`), so they are invertible (`ops_exist_sfG`; the positivity is in `SFAssemblyGauge`). (ii) For a fixed `u`,
the operators at `(e^{iX})^u` are holomorphic in `X` with values in `𝔤^c` (the domain `eq:regular-complex` of the
core) near a regular `X₀`: near `X₀` the fields are regular with a slightly larger constant (`regField_nhds`), the
covariance writes the operators at `(e^{iX})^u` as `Ad_u ∘ (operator at e^{iX}) ∘ Ad_u⁻¹`, and the operators at `e^{iX}`
are holomorphic in `X` (`*_analyticAt_sfL`).

* `regField_nhds`, `lieCForms`, `truncD_univ`, `AdF0_inv`, `AdF1_inv`, `AdCLM`;
* `ops_exist_sfG`, `Gp_analyticAt_sfG`, `PR_analyticAt_sfG`, `DeltaA_analyticAt_sfG`, `Gs_analyticAt_sfG`.
-/
import CoreLean.SFAssemblyGauge

open Finset Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open AverageHolo Lattices SFBox SFBox.SeqDomBox SequenceOperators CompressedInverse ConcretePairing

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`RegField` is open in the field**: near a field with the constant `α₁` the fields satisfy `RegField` with
`α₁ + ε` (the sets `Ω_i` are empty for `i > k`, so finitely many scales occur). -/
lemma regField_nhds (S : SeqDom) {X₀ : Fin 4 → Site (SequenceAverages.N0 S) → Mat} {α₁ ε : ℝ}
    (H : RegField S X₀ α₁) (hε : 0 < ε) : ∀ᶠ X in 𝓝 X₀, RegField S X (α₁ + ε) := by
  have hL : (1 : ℝ) ≤ S.L := by have := S.three_le_L; exact_mod_cast (by omega : 1 ≤ S.L)
  set K : ℝ := (S.L : ℝ) ^ (2 * S.k)
  have hK : 0 < K := by positivity
  set δ : ℝ := ε / (2 * K)
  have hδ : 0 < δ := by positivity
  have hpow : ∀ i m, i ≤ S.k → m ≤ 2 → (S.L : ℝ) ^ (m * i) ≤ K := fun i m hi hm =>
    pow_le_pow_right₀ hL (by nlinarith)
  filter_upwards [Metric.ball_mem_nhds X₀ hδ] with X hX
  have hent : ∀ μ x, ‖X μ x - X₀ μ x‖ < δ := fun μ x => by
    have h1 : ‖(X - X₀) μ x‖ ≤ ‖X - X₀‖ := (norm_le_pi_norm ((X - X₀) μ) x).trans (norm_le_pi_norm (X - X₀) μ)
    have h2 : ‖X - X₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hX
    exact lt_of_le_of_lt h1 h2
  have hik : ∀ i x, S.ef x ∈ S.Ω i → i ≤ S.k := fun i x hx => by
    by_contra h; rw [S.Ω_top i (by omega)] at hx; exact hx
  refine ⟨fun i x μ hx hx' => ?_, fun i x μ ν hx hx' => ?_⟩
  · have hi := hik i x hx
    have hKi : δ ≤ ε * ((S.L : ℝ) ^ i)⁻¹ := by
      have : (S.L : ℝ) ^ i ≤ K := by simpa using hpow i 1 hi (by norm_num)
      have hLi : 0 < (S.L : ℝ) ^ i := by positivity
      rw [show δ = ε / (2 * K) from rfl, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hε.le hLi (by linarith)
    calc ‖X μ x‖ ≤ ‖X₀ μ x‖ + ‖X μ x - X₀ μ x‖ := by
          have := norm_add_le (X₀ μ x) (X μ x - X₀ μ x); simpa using this
      _ ≤ α₁ * ((S.L : ℝ) ^ i)⁻¹ + ε * ((S.L : ℝ) ^ i)⁻¹ := add_le_add (H.hA i x μ hx hx') ((hent μ x).le.trans hKi)
      _ = (α₁ + ε) * ((S.L : ℝ) ^ i)⁻¹ := by ring
  · have hi := hik i x hx
    have hKi : 2 * δ ≤ ε * ((S.L : ℝ) ^ (2 * i))⁻¹ := by
      have : (S.L : ℝ) ^ (2 * i) ≤ K := hpow i 2 hi le_rfl
      have h2 : 2 * δ = ε / K := by simp only [δ]; field_simp
      rw [h2, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hε.le (by positivity) this
    have e : X μ (x + unit _ ν) - X μ x = (X₀ μ (x + unit _ ν) - X₀ μ x) + (X μ (x + unit _ ν) - X₀ μ (x + unit _ ν))
        - (X μ x - X₀ μ x) := by abel
    calc ‖X μ (x + unit _ ν) - X μ x‖
        ≤ ‖X₀ μ (x + unit _ ν) - X₀ μ x‖ + ‖X μ (x + unit _ ν) - X₀ μ (x + unit _ ν)‖ + ‖X μ x - X₀ μ x‖ := by
          rw [e]; exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ α₁ * ((S.L : ℝ) ^ (2 * i))⁻¹ + δ + δ := by
          gcongr
          · exact H.hdA i x μ ν hx hx'
          · exact (hent μ _).le
          · exact (hent μ x).le
      _ ≤ (α₁ + ε) * ((S.L : ℝ) ^ (2 * i))⁻¹ := by nlinarith

variable [NeZero N]

/-- The fields with values in `𝔤^c`, a subspace. -/
def lieCForms (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput) :
    Submodule ℂ (Fin 4 → Site (SequenceAverages.N0 S) → Mat) where
  carrier := {X | ∀ μ x, X μ x ∈ G.lieC}
  add_mem' {X Y} hX hY μ x := (G.mem_lieCSubmodule hG).1 (Submodule.add_mem _ (hX μ x) (hY μ x))
  zero_mem' μ x := (G.mem_lieCSubmodule hG).1 (Submodule.zero_mem _)
  smul_mem' c X hX μ x := (G.mem_lieCSubmodule hG).1 (Submodule.smul_mem _ c (hX μ x))

lemma truncD_univ (S : SeqDom) (X : Fin 4 → Site (SequenceAverages.N0 S) → Mat) : truncD S Set.univ X = X := by
  funext μ x; exact truncD_of_mem (mem_nearD_of_mem (Set.mem_univ x))

lemma AdF0_inv {n : ℕ} [NeZero n] (u : Site n → GLN) (f : Site n → Mat) : AdF0 u (AdF0 (fun x => (u x)⁻¹) f) = f := by
  funext x; simp only [AdF0]; rw [← Ad_mul, mul_inv_cancel, Ad_one]

lemma AdF1_inv {n : ℕ} [NeZero n] (u : Site n → GLN) (A : Fin 4 → Site n → Mat) :
    AdF1 u (AdF1 (fun x => (u x)⁻¹) A) = A := by
  funext μ x; simp only [AdF1]; rw [← Ad_mul, mul_inv_cancel, Ad_one]

/-- `Ad_W` as a continuous linear map. -/
def AdCLM (W : GLN) : Mat →L[ℂ] Mat :=
  LinearMap.toContinuousLinearMap { toFun := Ad W, map_add' := Ad_add W, map_smul' := Ad_smul W }

lemma AdCLM_apply (W : GLN) (Z : Mat) : AdCLM W Z = Ad W Z := rfl

/-- The analyticity on the subspace of a function which near the point is a continuous linear image of an analytic
function of the ambient field. -/
lemma analyticAt_subspace {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (V : Submodule ℂ E) {x₀ : E} (hx₀ : x₀ ∈ V) {f : E → F} (hf : AnalyticAt ℂ f x₀)
    (Φ : F →L[ℂ] F) {g : V → F} (hg : ∀ᶠ y in 𝓝 (⟨x₀, hx₀⟩ : V), g y = Φ (f y)) :
    AnalyticAt ℂ g ⟨x₀, hx₀⟩ := by
  have h1 : AnalyticAt ℂ (fun y : V => Φ (f y)) ⟨x₀, hx₀⟩ :=
    Φ.analyticAt _ |>.comp (hf.comp (V.subtypeL.analyticAt _))
  exact h1.congr (hg.mono fun y hy => hy.symm)

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(i) at the transforms**: the compressed kernels of `Δ'_𝖺`, `Q'G'²Q'^*` on `𝐁_D`, and `Δ_{𝖺,D}`
at `𝐔^u` are invertible, for the gauge transformations `u` with values in `G`. -/
theorem ops_exist_sfG (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → (∀ μ x, X μ x ∈ G.lieC) →
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        IsUnit (ckern (piF0 hG ΩD) (DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
            ((cfgX (truncD S ΩD X)).gauge u) 1)) ∧
          IsUnit (ckern (piB S hG ΩD) (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
            ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD)
            (Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (truncD S ΩD X)).gauge u))
            (QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
              ((cfgX (truncD S ΩD X)).gauge u)))) ∧
          IsUnit (ckern (piF1 hG ΩD) (DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
            ((cfgX (truncD S ΩD X)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := ops_exist_sfL G hGc hG hN hconn L hL
  obtain ⟨m2, -, a2, ha2, hC1⟩ := cov1_sfL G hGc hG hN hconn L hL
  obtain ⟨m3, -, a3, ha3, hC2⟩ := cov2_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 (max m2 m3), le_trans hm0 (le_max_left _ _), min a0 (min a2 a3),
    lt_min ha0 (lt_min ha2 ha3), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hU : ∀ x, ((u x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Mat), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  obtain ⟨h1, h2, h3⟩ := hT S hS (le_trans (le_max_left _ _) hm) hR X α₁ ΩD hwide hXr hα0
    (hαa.trans (min_le_left _ _)) hXc
  obtain ⟨-, hDA⟩ := hC1 S hS (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm) hR X α₁ ΩD hwide hXr hα0
    (hαa.trans ((min_le_right _ _).trans (min_le_left _ _))) hXc u huc hu2 1 ΩD
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  obtain ⟨hDP, hMop⟩ := hC2 S hS (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hm) hR X α₁ ΩD hwide hXr
    hα0 (hαa.trans ((min_le_right _ _).trans (min_le_right _ _))) hXc u huc hu2 1 ΩD
  exact ⟨ckern_conj_isUnit (SFCov.AdL0_mul_inv S u) (SFCov.AdL0_inv_mul S u) (piF0_AdL0 S hG ΩD u huc) hDP h1,
    ckern_conj_isUnit (SFCov.AdLB_mul_inv S u) (SFCov.AdLB_inv_mul S u) (piB_AdLB S hG ΩD u huc) hMop h2,
    ckern_conj_isUnit (SFCov.AdL1_mul_inv S u) (SFCov.AdL1_inv_mul S u) (piF1_AdL1 S hG ΩD u huc) hDA h3⟩

set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(ii) at the transforms**, `G'`: for a fixed gauge transformation `u` with values in `G`, the
operator at `(e^{iX})^u` is holomorphic in `X` with values in `𝔤^c` near `X = truncD Ω_D X₀`. -/
theorem Gp_analyticAt_sfG (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → ∀ (hXc : ∀ μ x, X μ x ∈ G.lieC),
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, AnalyticAt ℂ (fun Y : lieCForms S hG => Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u) 1 ΩD f) (⟨truncD S ΩD X, truncD_lieC hXc⟩ : lieCForms S hG) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gp_analyticAt_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC⟩ := cov0_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 m1, le_trans hm0 (le_max_left _ _), min a0 (a1 / 2), lt_min ha0 (by positivity), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hU : ∀ x, ((u x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Mat), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  have hAn := hT S hS (le_trans (le_max_left _ _) hm) hR X α₁ ΩD hwide hXr hα0 (hαa.trans (min_le_left _ _)) hXc
  have hRt := regField_truncD (fun x hx => (hwide x hx).1) hXr hα0
  have h0 : ∀ᶠ Y in 𝓝 (truncD S ΩD X), RegField S Y (α₁ + a1 / 2) := regField_nhds S hRt (by positivity)
  have hev : ∀ᶠ (Y : lieCForms S hG) in 𝓝 (⟨truncD S ΩD X, truncD_lieC hXc⟩ : lieCForms S hG),
      RegField S Y.1 (α₁ + a1 / 2) :=
    (continuous_subtype_val.tendsto (⟨truncD S ΩD X, truncD_lieC hXc⟩ : lieCForms S hG)).eventually h0
  have hα' : α₁ + a1 / 2 ≤ a1 := by have := hαa.trans (min_le_right _ _); linarith
  have hcovY : ∀ Y : lieCForms S hG, RegField S (Y : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (α₁ + a1 / 2) →
      ∀ lam, Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) 1 ΩD lam) := fun Y hY => by
    have h := hC S hS (le_trans (le_max_right _ _) hm) hR (Y : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
      (α₁ + a1 / 2) Set.univ (fun x _ => ⟨Set.mem_univ _, fun _ => Set.mem_univ _⟩)
      ⟨fun i x μ _ => hY.hA i x μ, fun i x μ ν _ _ => hY.hdA i x μ ν⟩ (by positivity) hα' (fun μ x => Y.2 μ x)
      u huc hu2 1 ΩD
    rw [truncD_univ] at h
    exact h.1
  intro f
  refine analyticAt_subspace (lieCForms S hG) (truncD_lieC hXc) (hAn (AdF0 (fun x => (u x)⁻¹) f))
    (LinearMap.toContinuousLinearMap (SFCov.AdL0 S u)) ?_
  filter_upwards [hev] with Y hY
  calc Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u) 1 ΩD f = Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u) 1 ΩD (AdF0 u (AdF0 (fun x => (u x)⁻¹) f)) := by
        rw [AdF0_inv]
    _ = _ := hcovY Y hY _


set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(ii) at the transforms**, `(Q'G'²Q'^*)^{-1}`, `P`, `R`: for a fixed gauge transformation `u` with values in `G`, the
operator at `(e^{iX})^u` is holomorphic in `X` with values in `𝔤^c` near `X = truncD Ω_D X₀`. -/
theorem PR_analyticAt_sfG (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → ∀ (hXc : ∀ μ x, X μ x ∈ G.lieC),
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        (∀ (μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ) b, AnalyticAt ℂ (fun Y : lieCForms S hG => cinv (piB S hG ΩD) (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u) 1 ΩD) (Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u)) (QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u))) μ b) (⟨truncD S ΩD X, truncD_lieC hXc⟩ : lieCForms S hG)) ∧ (∀ (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) z, AnalyticAt ℂ (fun Y : lieCForms S hG => PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u) 1 ΩD f z) (⟨truncD S ΩD X, truncD_lieC hXc⟩ : lieCForms S hG)) ∧ (∀ (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) z, AnalyticAt ℂ (fun Y : lieCForms S hG => RsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u) 1 ΩD f z) (⟨truncD S ΩD X, truncD_lieC hXc⟩ : lieCForms S hG)) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := PR_analyticAt_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC⟩ := cov0_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 m1, le_trans hm0 (le_max_left _ _), min a0 (a1 / 2), lt_min ha0 (by positivity), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hU : ∀ x, ((u x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Mat), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  have hAn := hT S hS (le_trans (le_max_left _ _) hm) hR X α₁ ΩD hwide hXr hα0 (hαa.trans (min_le_left _ _)) hXc
  have hRt := regField_truncD (fun x hx => (hwide x hx).1) hXr hα0
  have h0 : ∀ᶠ Y in 𝓝 (truncD S ΩD X), RegField S Y (α₁ + a1 / 2) := regField_nhds S hRt (by positivity)
  have hev : ∀ᶠ (Y : lieCForms S hG) in 𝓝 (⟨truncD S ΩD X, truncD_lieC hXc⟩ : lieCForms S hG),
      RegField S Y.1 (α₁ + a1 / 2) :=
    (continuous_subtype_val.tendsto (⟨truncD S ΩD X, truncD_lieC hXc⟩ : lieCForms S hG)).eventually h0
  have hα' : α₁ + a1 / 2 ≤ a1 := by have := hαa.trans (min_le_right _ _); linarith
  have hcovY : ∀ Y : lieCForms S hG, RegField S (Y : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (α₁ + a1 / 2) →
      (∀ μ : SequenceIndex.BPt S → Matrix (Fin N) (Fin N) ℂ, cinv (piB S hG ΩD) (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u) 1 ΩD) (Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u)) (QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u))) (fun y => Ad (SFCov.uB S u y) (μ y)) = fun y => Ad (SFCov.uB S u y) (cinv (piB S hG ΩD) (Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) 1 ΩD) (Qpseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))) (QpseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)))) μ y)) ∧ (∀ lam, PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (PsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) 1 ΩD lam)) ∧ (∀ lam, RsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u) 1 ΩD (AdF0 u lam) = AdF0 u (RsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) 1 ΩD lam)) := fun Y hY => by
    have h := hC S hS (le_trans (le_max_right _ _) hm) hR (Y : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
      (α₁ + a1 / 2) Set.univ (fun x _ => ⟨Set.mem_univ _, fun _ => Set.mem_univ _⟩)
      ⟨fun i x μ _ => hY.hA i x μ, fun i x μ ν _ _ => hY.hdA i x μ ν⟩ (by positivity) hα' (fun μ x => Y.2 μ x)
      u huc hu2 1 ΩD
    rw [truncD_univ] at h
    exact ⟨h.2.2.2, h.2.1, h.2.2.1⟩
  obtain ⟨hB, hP, hRs⟩ := hAn
  refine ⟨fun μ b => ?_, fun f z => ?_, fun f z => ?_⟩
  · refine analyticAt_subspace (lieCForms S hG) (truncD_lieC hXc)
      (hB (fun y => Ad (SFCov.uB S u y)⁻¹ (μ y)) b) (AdCLM (SFCov.uB S u b)) ?_
    filter_upwards [hev] with Y hY
    have e : μ = fun y => Ad (SFCov.uB S u y) (Ad (SFCov.uB S u y)⁻¹ (μ y)) := by
      funext y; rw [← Ad_mul, mul_inv_cancel, Ad_one]
    rw [AdCLM_apply]
    conv_lhs => rw [e]
    rw [(hcovY Y hY).1]
  · refine analyticAt_subspace (lieCForms S hG) (truncD_lieC hXc) (hP (AdF0 (fun x => (u x)⁻¹) f) z)
      (AdCLM (u z)) ?_
    filter_upwards [hev] with Y hY
    rw [AdCLM_apply]
    conv_lhs => rw [← AdF0_inv u f]
    rw [(hcovY Y hY).2.1]; rfl
  · refine analyticAt_subspace (lieCForms S hG) (truncD_lieC hXc) (hRs (AdF0 (fun x => (u x)⁻¹) f) z)
      (AdCLM (u z)) ?_
    filter_upwards [hev] with Y hY
    rw [AdCLM_apply]
    conv_lhs => rw [← AdF0_inv u f]
    rw [(hcovY Y hY).2.2]; rfl


set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(ii) at the transforms**, `Δ_{𝖺,D}`: for a fixed gauge transformation `u` with values in `G`, the
operator at `(e^{iX})^u` is holomorphic in `X` with values in `𝔤^c` near `X = truncD Ω_D X₀`. -/
theorem DeltaA_analyticAt_sfG (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → ∀ (hXc : ∀ μ x, X μ x ∈ G.lieC),
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ A : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, AnalyticAt ℂ (fun Y : lieCForms S hG => DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') A) (⟨truncD S ΩD X, truncD_lieC hXc⟩ : lieCForms S hG) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := DeltaA_analyticAt_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC⟩ := cov1_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 m1, le_trans hm0 (le_max_left _ _), min a0 (a1 / 2), lt_min ha0 (by positivity), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hU : ∀ x, ((u x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Mat), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  have hAn := hT S hS (le_trans (le_max_left _ _) hm) hR X α₁ ΩD hwide hXr hα0 (hαa.trans (min_le_left _ _)) hXc
  have hRt := regField_truncD (fun x hx => (hwide x hx).1) hXr hα0
  have h0 : ∀ᶠ Y in 𝓝 (truncD S ΩD X), RegField S Y (α₁ + a1 / 2) := regField_nhds S hRt (by positivity)
  have hev : ∀ᶠ (Y : lieCForms S hG) in 𝓝 (⟨truncD S ΩD X, truncD_lieC hXc⟩ : lieCForms S hG),
      RegField S Y.1 (α₁ + a1 / 2) :=
    (continuous_subtype_val.tendsto (⟨truncD S ΩD X, truncD_lieC hXc⟩ : lieCForms S hG)).eventually h0
  have hα' : α₁ + a1 / 2 ≤ a1 := by have := hαa.trans (min_le_right _ _); linarith
  have hcovY : ∀ Y : lieCForms S hG, RegField S (Y : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (α₁ + a1 / 2) →
      DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') * SFCov.AdL1 S u = SFCov.AdL1 S u * DeltaAD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') := fun Y hY => by
    have h := hC S hS (le_trans (le_max_right _ _) hm) hR (Y : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
      (α₁ + a1 / 2) Set.univ (fun x _ => ⟨Set.mem_univ _, fun _ => Set.mem_univ _⟩)
      ⟨fun i x μ _ => hY.hA i x μ, fun i x μ ν _ _ => hY.hdA i x μ ν⟩ (by positivity) hα' (fun μ x => Y.2 μ x)
      u huc hu2 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    rw [truncD_univ] at h
    exact h.2
  intro A
  refine analyticAt_subspace (lieCForms S hG) (truncD_lieC hXc) (hAn (AdF1 (fun x => (u x)⁻¹) A))
    (LinearMap.toContinuousLinearMap (SFCov.AdL1 S u)) ?_
  filter_upwards [hev] with Y hY
  have h := LinearMap.congr_fun (hcovY Y hY) (AdF1 (fun x => (u x)⁻¹) A)
  simp only [Module.End.mul_apply, SFCov.AdL1_apply, AdF1_inv] at h
  exact h


set_option maxHeartbeats 3200000 in
/-- **`thm:small-field`(ii) at the transforms**, `G_D`: for a fixed gauge transformation `u` with values in `G`, the
operator at `(e^{iX})^u` is holomorphic in `X` with values in `𝔤^c` near `X = truncD Ω_D X₀`. -/
theorem Gs_analyticAt_sfG (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → m0 ≤ S.mM → 21 * L ≤ S.R →
      ∀ (X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (α₁ : ℝ)
        (ΩD : Set (Site (SequenceAverages.N0 S))), (∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD) →
        RegFieldOn S ΩD X α₁ → 0 ≤ α₁ → α₁ ≤ a → ∀ (hXc : ∀ μ x, X μ x ∈ G.lieC),
        ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
        ∀ J : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, AnalyticAt ℂ (fun Y : lieCForms S hG => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') J) (⟨truncD S ΩD X, truncD_lieC hXc⟩ : lieCForms S hG) := by
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m0, hm0, a0, ha0, hT⟩ := Gs_analyticAt_sfL G hGc hG hN hconn L hL
  obtain ⟨m1, -, a1, ha1, hC⟩ := cov1_sfL G hGc hG hN hconn L hL
  refine ⟨max m0 m1, le_trans hm0 (le_max_left _ _), min a0 (a1 / 2), lt_min ha0 (by positivity), ?_⟩
  intro S hS hm hR X α₁ ΩD hwide hXr hα0 hαa hXc u huG
  have hU : ∀ x, ((u x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  have huc : ∀ x, u x ∈ G.complexified := fun x => hGG (huG x)
  have hu2 : ∀ x (Z : Mat), ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := fun x Z => by
    rw [SupportCont.opNorm_Ad_unitary (hU x)]; linarith [norm_nonneg Z]
  have hAn := hT S hS (le_trans (le_max_left _ _) hm) hR X α₁ ΩD hwide hXr hα0 (hαa.trans (min_le_left _ _)) hXc
  have hRt := regField_truncD (fun x hx => (hwide x hx).1) hXr hα0
  have h0 : ∀ᶠ Y in 𝓝 (truncD S ΩD X), RegField S Y (α₁ + a1 / 2) := regField_nhds S hRt (by positivity)
  have hev : ∀ᶠ (Y : lieCForms S hG) in 𝓝 (⟨truncD S ΩD X, truncD_lieC hXc⟩ : lieCForms S hG),
      RegField S Y.1 (α₁ + a1 / 2) :=
    (continuous_subtype_val.tendsto (⟨truncD S ΩD X, truncD_lieC hXc⟩ : lieCForms S hG)).eventually h0
  have hα' : α₁ + a1 / 2 ≤ a1 := by have := hαa.trans (min_le_right _ _); linarith
  have hcovY : ∀ Y : lieCForms S hG, RegField S (Y : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (α₁ + a1 / 2) →
      ∀ A, GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) ((cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)).gauge u) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') (AdF1 u A) = AdF1 u (GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX (Y : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) 1 ΩD (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne') A) := fun Y hY => by
    have h := hC S hS (le_trans (le_max_right _ _) hm) hR (Y : Fin 4 → Site (SequenceAverages.N0 S) → Mat)
      (α₁ + a1 / 2) Set.univ (fun x _ => ⟨Set.mem_univ _, fun _ => Set.mem_univ _⟩)
      ⟨fun i x μ _ => hY.hA i x μ, fun i x μ ν _ _ => hY.hdA i x μ ν⟩ (by positivity) hα' (fun μ x => Y.2 μ x)
      u huc hu2 1 ΩD
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
    rw [truncD_univ] at h
    exact h.1
  intro J
  refine analyticAt_subspace (lieCForms S hG) (truncD_lieC hXc) (hAn (AdF1 (fun x => (u x)⁻¹) J))
    (LinearMap.toContinuousLinearMap (SFCov.AdL1 S u)) ?_
  filter_upwards [hev] with Y hY
  have h := hcovY Y hY (AdF1 (fun x => (u x)⁻¹) J)
  rw [AdF1_inv] at h
  exact h


end SFBounds
end CoreLean

end
