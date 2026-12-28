module

public import CoreLean.WilsonLoop.Core.OldTestsData

@[expose] public section

/-!
# The Numbers of the Old Tests

Core (`BALABAN_CORE.tex`), `lem:old-tests`: for the numbers `K` of `thm:minimiser` and a large block size `M_c` there are numbers `c₈`, `C₁₂`, `δ₂` for which the conclusion of the lemma holds
for the tests of every cube system.

* `MinimiserConstants.exists_oldTests_plaquettes`: the assertion (i).
* `MinimiserConstants.isRegularData_afterStep`: the regularity of the new data, the first assertion of (ii).
* `MinimiserConstants.exists_oldTests_minimiser`: the minimal configuration of the step, the other assertions of (ii).
* `MinimiserConstants.exists_oldTests_inside`: the assertion (iii).
* `MinimiserConstants.exists_oldTests`: the lemma.
-/

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid DomainSeq Cubes

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The factor `e^{-δ M₂ R}` with `δ ≥ ¼ δ₂` and `R ≥ R_{n+1}` against the factor of the lemma. -/
theorem OldTestsConstants.exp_mul_le_of_tailBound (O : OldTestsConstants) {C : CubeSystem} {j : ℕ} {R : ℕ} (hR : C.R j ≤ R) {δ : ℝ} (hδ : O.δ₂ ≤ 4 * δ) (hC : 1 ≤ O.C₁₂) {q ϑ : ℝ} (hq : 0 ≤ q)
    (h : O.tailBound C j * q ≤ ϑ) : Real.exp (-δ * (C.M₂ * R)) ≤ 1 ∧ Real.exp (-δ * (C.M₂ * R)) * q ≤ ϑ ∧ O.C₁₂ * (Real.exp (-δ * (C.M₂ * R)) * q) ≤ O.tailBound C j * q := by
  have hδ0 : 0 < δ := by linarith only [O.δ₂_pos, hδ]
  have hR' : (C.R j : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : Real.exp (-δ * (C.M₂ * R)) ≤ Real.exp (-(O.δ₂ * C.M₂ * C.R j) / 4) := by
    refine Real.exp_le_exp.2 ?_
    have h2 : O.δ₂ * (C.M₂ * C.R j : ℝ) ≤ 4 * δ * (C.M₂ * R) := mul_le_mul hδ (mul_le_mul_of_nonneg_left hR' (Nat.cast_nonneg _)) (by positivity) (by positivity)
    linarith only [h2]
  have h3 : O.C₁₂ * (Real.exp (-δ * (C.M₂ * R)) * q) ≤ O.tailBound C j * q := by
    rw [OldTestsConstants.tailBound, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hq) O.C₁₂_nonneg
  have h4 : 0 ≤ Real.exp (-δ * (C.M₂ * R)) * q := by positivity
  exact ⟨Real.exp_le_one_iff.2 (by rw [neg_mul]; exact neg_nonpos.2 (by positivity)), (le_mul_of_one_le_left h4 hC).trans (h3.trans h), h3⟩

/-- The real form of the hypotheses on `ε̂`. -/
theorem HistoryTests.OldTestsParams.real {C : CubeSystem} {H : HistoryTests C G} {O : OldTestsConstants} {n : ℕ} (hnum : H.OldTestsNumbers O n) {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
    {hLR : 27 < 8 * C.L * C.R (n + 1)} {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ} (h : H.OldTestsParams O ℓ σ hLR W ε) :
    (H.ε n).toReal ≤ ε ∧ O.tailBound C (n + 1) * ε ≤ (H.ϑ n).toReal := by
  obtain ⟨-, -, -, -, -, -, -, hϑ⟩ := hnum.real
  have h1 := h.pos hnum
  exact ⟨ENNReal.toReal_le_of_le_ofReal h1.le h.ε_le, (ENNReal.ofReal_le_iff_le_toReal hϑ).1 h.tailBound_mul_le⟩

/-- **The data of the new sequence are regular** (Core, `lem:old-tests`(ii), first assertion): in the layers up to `n` they are the data of the label, and the plaquettes of `M(V_n)` in the new layer
are bounded by the tests. -/
theorem MinimiserConstants.isRegularData_afterStep [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {C : CubeSystem} {eMc : ℕ} {heMc : eMc ≤ C.mT}
    {H : HistoryTests C G} (hP : H.cubeTest = K.cubeTestParams hr hG C eMc heMc) (hF : K.FitsCubes C eMc) {O : OldTestsConstants} {n : ℕ} {hk : n < C.k} {ℓ : Label C n} {σ : ℓ.StepChoice hk}
    {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)} {V : Data G C.toScales} {heM₁ : K.eM₁ ≤ C.mT + C.k} {W : (ℓ.step σ hLR).toDomainSeq.Support K.eM₁ heM₁ K.R₂} {ε : ℝ}
    (hnum : H.OldTestsNumbers O n) (h1 : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0) (hreg : H.OldTestsRegular O ℓ σ hLR Vn V W ε) :
    IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W.sites (Data.afterStep H.cubeTest.hr n hk V Vn) (H.newDataConstant ε) := fun j hj p hp hpW => by
  obtain ⟨hp0, ⟨x₀, hx₀, hx₀Ω⟩, hp1⟩ := (ℓ.step σ hLR).toDomainSeq.mem_layerPlaquettes.1 hp
  rcases le_or_gt j n with hjn | hjn
  · have hΩ : (ℓ.step σ hLR).toDomainSeq.Ω j = ℓ.toDomainSeq.Ω j := ℓ.step_Ω_of_ne σ hLR (by omega)
    have hd : dataPlaqField H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq (Data.afterStep H.cubeTest.hr n hk V Vn) j hj =
        dataPlaqField H.cubeTest.hr ℓ.toDomainSeq (Function.update V n Vn) j hj :=
      dataPlaqField_congr_seq hj hΩ fun i hi => Data.afterStep_of_ne_succ (by omega)
    rw [hd]
    refine hreg.isRegularData j hj p (ℓ.toDomainSeq.mem_layerPlaquettes.2 ⟨hp0, ⟨x₀, hx₀, hΩ ▸ hx₀Ω⟩, fun x hx hxΩ => ?_⟩) hpW
    rcases hjn.eq_or_lt with rfl | hlt
    · have h2 : x ∈ ℓ.Ω (j + 1) := hxΩ
      rw [ℓ.Ω_of_lt (j + 1) j.lt_succ_self] at h2
      exact Finset.notMem_empty _ h2
    · have h2 : (ℓ.step σ hLR).toDomainSeq.Ω (j + 1) = ℓ.toDomainSeq.Ω (j + 1) := ℓ.step_Ω_of_ne σ hLR (by omega)
      exact hp1 x hx (h2 ▸ hxΩ)
  obtain rfl : j = n + 1 := by
    by_contra hne
    have h2 : x₀ ∈ (ℓ.step σ hLR).Ω j := hx₀Ω
    rw [(ℓ.step σ hLR).Ω_of_lt j (by omega)] at h2
    exact Finset.notMem_empty _ h2
  have hd : dataPlaqField H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq (Data.afterStep H.cubeTest.hr n hk V Vn) (n + 1) hj = stepAverage C.toScales H.cubeTest.hr n hk Vn := by
    funext μ y
    have e1 : Data.afterStep H.cubeTest.hr n hk V Vn n = Vn := (Data.afterStep_of_ne_succ (by omega)).trans (Function.update_self ..)
    simp only [dataPlaqField, Data.afterStep_succ, e1]
    split_ifs <;> rfl
  rw [hd]
  have hΩ₂ : x₀ ∈ ℓ.stepTestRegion σ.region := ℓ.unionSites_region_subset_stepTestRegion σ.region (by have h2 : x₀ ∈ (ℓ.step σ hLR).Ω (n + 1) := hx₀Ω; rwa [ℓ.step_Ω_succ σ hLR] at h2)
  have h2 := plaqDev_stepAverage_le_of_ne_zero hP hF hnum ((isUnion_unionSites _).of_dvd (C.s_side_dvd_r hk)) h1 hp0.ne hx₀ hΩ₂
  have h3 : (plaqDev (stepAverage C.toScales H.cubeTest.hr n hk Vn) p : ℝ) ≤ 2 * ((1 + H.κs) * (H.ε (n + 1)).toReal) := by
    clear hreg hd
    obtain ⟨P, κs, ε, ϑ, 𝔱⟩ := H
    obtain rfl : P = _ := hP
    exact h2
  obtain ⟨hn1, -, hn3, -, -, -, -, -⟩ := hnum.real
  obtain ⟨hε, -⟩ := hreg.toOldTestsParams.real hnum
  have hκ := hnum.κs_pos
  have hL : (2 : ℝ) ≤ (C.L : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
    calc (2 : ℝ) ≤ 3 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 2
  refine h3.trans ?_
  rw [HistoryTests.newDataConstant]
  have h4 : (H.ε (n + 1)).toReal ≤ (C.L : ℝ) ^ 2 * ε := hn3.trans (mul_le_mul hL hε hn1.le (by positivity))
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * (1 + H.κs))
  linarith only [h5]

namespace MinimiserConstants

variable [NeZero N] {r : ℝ}

/-- **`lem:old-tests`(i)** (Core): the old plaquette tests and the transports near the new region. -/
theorem exists_oldTests_plaquettes [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ O : OldTestsConstants, O.c₈ ≤ c → 1 ≤ O.C₁₂ → O.δ₂ ≤ 4 * δ → ∀ {C : CubeSystem} {eMc : ℕ} {heMc : eMc ≤ C.mT} {H : HistoryTests C G}, H.cubeTest = K.cubeTestParams hr hG C eMc heMc →
      K.FitsCubes C eMc → ∀ {n : ℕ} {hk : n < C.k} {ℓ : Label C n} {σ : ℓ.StepChoice hk} {Vn : GField G (C.cellNum n)}, H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn →
      (∀ c ∈ (C.s n hk.le).inner ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region)), H.cubeTest.plaquetteTest n hk.le c Vn ≤ H.ε n) ∧
      ∀ z : Site (C.cellNum n), (C.cells (n + 1) hk).centre (parent (C.cells n hk.le) (C.cells (n + 1) hk) z) ∈ (C.r (n + 1) hk).unionSites (enlarge ↑σ.region) →
        (‖((H.𝔱.transport n hk Vn z : GLN) : Mat) - 1‖₊ : ℝ≥0∞) < H.ε n := by
  obtain ⟨e₀, R₀, H₁⟩ := exists_cubeTest_le (G := G) hr hG L
  obtain ⟨c₂, C₀, hc₂, hC₀, H₂⟩ := exists_forall_isTested_bounds (G := G) hr hG L
  refine ⟨e₀, R₀, fun K hK he hR₂ => ?_⟩
  obtain ⟨c₁, C₁, δ, hc₁, hC₁, hδ, H₃⟩ := H₁ K hK he hR₂
  have hC₀0 : 0 < C₀ := one_pos.trans_le hC₀
  refine ⟨min (min 1 (min c₁ c₂ / (5 + 10 * C₀))) (min (1 / (20 * C₁ * (1 + C₀))) (1 / (50 * C₀))), δ,
    lt_min (lt_min one_pos (div_pos (lt_min hc₁ hc₂) (by positivity))) (lt_min (by positivity) (by positivity)), hδ, ?_⟩
  intro O hO hO1 hOδ C eMc heMc H hP hF n hk ℓ σ Vn hnum hpass
  obtain rfl := hF.L_eq
  have hO₁ : O.c₈ ≤ 1 := hO.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hO₂ : O.c₈ * (5 + 10 * C₀) ≤ min c₁ c₂ := (le_div_iff₀ (by positivity)).1 (hO.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hO₃ : O.c₈ * (20 * C₁ * (1 + C₀)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hO.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hO₄ : O.c₈ * (50 * C₀) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hO.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hT := isTested_of_ne_zero hP hnum hpass.1 hpass.2
  have hκs := hnum.κs_le
  have hκ0 := hnum.κs_pos
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8⟩ := hnum.real
  have hεn : H.ε n = ENNReal.ofReal (H.ε n).toReal := (ENNReal.ofReal_toReal hnum.ε_ne_top).symm
  have hRn : C.R (n + 1) ≤ C.R n := Nat.pow_le_pow_right C.L_pos (C.eR_succ_le n hk)
  have h50 := hnum.fifty_le_R
  have hXu : (C.s (n + 1) hk).IsUnion (ℓ.stepTestRegion σ.region) := (isUnion_unionSites _).of_dvd (C.s_side_dvd_r hk)
  obtain ⟨hx1, hx2, -⟩ := O.exp_mul_le_of_tailBound hRn hOδ hO1 hn1.le hn7
  have hP2 := fun {p} hp {x} hx hxX => (plaqDev_stepAverage_le_of_ne_zero (r := r) hP hF hnum hXu hpass.1 (p := p) hp (x := x) hx hxX)
  set q := (H.ε n).toReal with hq
  set q' := (H.ε (n + 1)).toReal with hq'
  set ϑ := (H.ϑ n).toReal with hϑ
  have hϑq : ϑ ≤ q := hn5.trans (mul_le_of_le_one_left hn1.le hO₁)
  have hbq : (5 + 10 * C₀) * q ≤ min c₁ c₂ := by
    refine le_trans ?_ hO₂
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [hn6, hn1]) (by positivity)
  have hq0 : 0 ≤ C₀ * q := by positivity
  have hq'0 : 0 ≤ q' := by linarith only [hn1, hn2]
  have hsm : ∀ {y : ℝ}, y ≤ 5 / 2 * q → y ≤ min c₁ c₂ := fun hy => by linarith only [hy, hbq, hq0, hn1]
  have ha : 5 / 4 * q' ≤ 5 / 2 * q := by linarith only [hn3]
  have ht : 5 / 4 * (2 * ϑ) ≤ 5 / 2 * q := by linarith only [hϑq]
  have ha0 : 0 ≤ 5 / 4 * q' := by positivity
  have ht0 : 0 ≤ 5 / 4 * (2 * ϑ) := by positivity
  obtain ⟨hB₁, hB₂, -⟩ := H₂ hK hF (by omega : 20 ≤ C.R (n + 1)) hXu ha0 ((hsm ha).trans (min_le_right _ _)) ht0 ((hsm ht).trans (min_le_right _ _)) hT
  have hL9 : (9 : ℝ) ≤ (C.L : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
    calc (9 : ℝ) = 3 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 2
  have haL : 5 / 4 * q' / (C.L : ℝ) ^ 2 ≤ 5 / 18 * q := (div_le_div_of_nonneg_left ha0 (by norm_num) hL9).trans (by linarith only [hn3])
  have hC₀ϑ : C₀ * ϑ ≤ 1 / 50 * q := by
    have h1 := mul_le_mul_of_nonneg_left hn5 hC₀0.le
    have h2 := mul_le_mul_of_nonneg_right hO₄ hn1.le
    linarith only [h1, h2]
  have hC₀q : C₀ * ϑ ≤ C₀ * q := mul_le_mul_of_nonneg_left hϑq hC₀0.le
  have hΩ : (C.r (n + 1) hk).unionSites (enlarge (σ.region : Finset _)) ⊆ ℓ.stepTestRegion σ.region := unionSites_mono (subset_enlarge _)
  constructor
  · intro c hc
    have hEu : (C.s (n + 1) hk).IsUnion ((C.r (n + 1) hk).unionSites (enlarge (σ.region : Finset _))) := (isUnion_unionSites _).of_dvd (C.s_side_dvd_r hk)
    have hx0 : (C.s n hk.le).centre c ∈ (C.r (n + 1) hk).unionSites (enlarge (σ.region : Finset _)) := mem_inner.1 hc (mem_sites.2 ((C.s n hk.le).cubeOf_centre c))
    set c' := (C.s (n + 1) hk).cubeOf ((C.s n hk.le).centre c) with hc'
    have hcc : (C.s n hk.le).sites c ⊆ (C.s (n + 1) hk).sites c' := by
      have h1 := sites_cubeOf_subset_succ (hk := hk) ((C.s n hk.le).centre c)
      rwa [(C.s n hk.le).cubeOf_centre c] at h1
    have h4 : cubeSupport C (n + 1) hk c' 4 ⊆ ℓ.stepTestRegion σ.region := cubeSupport_subset_unionSites_enlarge_of_subset (hEu _ hx0) (by norm_num)
    have hbV : ∀ p : Site (C.cellNum n) × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 → plaqCornerSites n hk.le p ⊆ cubeSupport C n hk.le c 4 → (plaqDev Vn p : ℝ) ≤ 2 * (5 / 4 * q' / (C.L : ℝ) ^ 2) + 4 * (C₀ * (5 / 4 * (2 * ϑ))) := fun p hp hpc =>
      have hy : (C.cells n hk.le).centre p.1 ∈ plaqCornerSites n hk.le p := by simp [plaqCornerSites]
      hB₁ p hp ⟨_, hy, h4 (cubeSupport_subset_cubeSupport_succ hcc 4 (hpc hy))⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [hεn]
      refine plaquetteTest_zero_le (fun p hp hpc => (hbV p hp (hpc.trans (cubeSupport_mono C 0 hk.le c (by norm_num)))).trans ?_) hn1.le
      linarith only [haL, hC₀ϑ, hn1]
    · have h5 := H₃ hF (heMc := heMc) (n := n) (hk := hk) (by omega) (by omega) (V := Vn) c c' hcc ha0 ((hsm ha).trans (min_le_left _ _)) ht0 ((hsm ht).trans (min_le_left _ _))
        (b := (5 + 10 * C₀) * q) (by positivity) (hbq.trans (min_le_left _ _)) (hT c' (mem_inner.2 ((hEu _ hx0).trans hΩ))) (fun p hp hpc => ?_) fun p hp hpc => (hbV p hp hpc).trans ?_
      · rw [CubeTestParams.plaquetteTest_of_ne_zero _ hn0.ne', hεn]
        have h6 : H.cubeTest.test n hk.le c Vn = cubeTest C hr eMc K.M₁ heMc n hk.le c hG K.a₀v K.a₁v Vn := by rw [hP]; rfl
        rw [h6]
        refine h5.trans (ENNReal.ofReal_le_ofReal ?_)
        set x := Real.exp (-δ * (C.M₂ * C.R n)) with hx
        have h7 : x * ((5 + 10 * C₀) * q + 5 / 4 * (2 * ϑ)) ≤ (5 + 10 * C₀) * ϑ + 5 / 2 * ϑ := by
          have h8 := mul_le_mul_of_nonneg_left hx2 (by positivity : 0 ≤ 5 + 10 * C₀)
          have h9 := mul_le_mul_of_nonneg_right hx1 hn4.le
          linarith only [h8, h9]
        have h10 : C₁ * (5 / 4 * (2 * ϑ) + x * ((5 + 10 * C₀) * q + 5 / 4 * (2 * ϑ))) ≤ C₁ * (10 * (1 + C₀) * ϑ) := mul_le_mul_of_nonneg_left (by linarith only [h7]) hC₁.le
        have h11 := mul_le_mul_of_nonneg_left hn5 (by positivity : 0 ≤ C₁ * (10 * (1 + C₀)))
        have h12 := mul_le_mul_of_nonneg_right hO₃ hn1.le
        linarith only [haL, h10, h11, h12, hn1]
      · have hy : (C.cells (n + 1) hk).centre p.1 ∈ plaqCornerSites (n + 1) hk p := by simp [plaqCornerSites]
        have h7 := hP2 hp hy (h4 (hpc hy))
        have h8 : (1 + H.κs) * q' ≤ 5 / 4 * q' := mul_le_mul_of_nonneg_right (by linarith only [hκs]) hq'0
        linarith only [h7, h8, ha, hq0]
      · linarith only [haL, hC₀q, hn1]
  · intro z hz
    have hdvd := C.cells_side_dvd_cells hk.le hk n.le_succ
    have hzX : (C.cells n hk.le).centre z ∈ ℓ.stepTestRegion σ.region := by
      have hu : (C.cells (n + 1) hk).IsUnion (ℓ.stepTestRegion σ.region) := (isUnion_unionSites _).of_dvd (C.cells_side_dvd_r hk)
      rw [hu.mem_iff_centre]
      exact Eq.mp (congrArg (· ∈ ℓ.stepTestRegion σ.region) (congrArg (C.cells (n + 1) hk).centre (cubeOf_centre_eq_parent hdvd z).symm)) (hΩ hz)
    have h1 := (congrArg (fun w : Site (C.cellNum n) => ‖(((TransportRule.mean C.toScales hr hG).transport n hk Vn w : GLN) : Mat) - 1‖) ((C.cells n hk.le).cubeOf_centre z)).symm.trans_le
      (hB₂ _ hzX)
    have h2 : H.𝔱 = TransportRule.mean C.toScales hr hG := by
      have h3 := hnum.usesMean
      clear * - h3 hP
      obtain ⟨P, κs, ε, ϑ, 𝔱⟩ := H
      obtain rfl : P = _ := hP
      exact h3
    rw [h2, hεn, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_lt_ofReal_iff hn1]
    exact h1.trans_lt (by linarith only [hC₀ϑ, hn1])

/-- **`lem:old-tests`(ii)** (Core): the minimal configuration of the step on the new region, and its averages near the bonds of the step. -/
theorem exists_oldTests_minimiser [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∃ c δ C' : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ O : OldTestsConstants, O.c₈ ≤ c → 1 ≤ O.C₁₂ → C' ≤ O.C₁₂ → O.δ₂ ≤ 4 * δ → ∀ {C : CubeSystem} {eMc : ℕ} {heMc : eMc ≤ C.mT} {H : HistoryTests C G},
      H.cubeTest = K.cubeTestParams hr hG C eMc heMc → K.FitsCubes C eMc → ∀ {n : ℕ} {hk : n < C.k} {ℓ : Label C n} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
      {Vn : GField G (C.cellNum n)} {V : Data G C.toScales} {heM₁ : K.eM₁ ≤ C.mT + C.k} {W : (ℓ.step σ hLR).toDomainSeq.Support K.eM₁ heM₁ K.R₂} {ε : ℝ},
      H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn → H.OldTestsRegular O ℓ σ hLR Vn V W ε →
      (ℓ.step σ hLR).toDomainSeq.HasSmallPlaquettes (n + 1) (H.stepMinimiser ℓ σ hLR W.sites V Vn) (2 * K.B₃ * (H.ε (n + 1)).toReal) ∧
      ∀ b ∈ C.stepBonds hk σ.region, bondDeviation Vn (H.stepEvaluationField ℓ σ hLR W.sites V Vn) b ≤ ENNReal.ofReal O.C₁₂ * H.ε n := by
  obtain ⟨e₀, R₀, H₁⟩ := exists_step_sub_cubeField_le (G := G) hr hG L
  obtain ⟨c₂, C₀, hc₂, hC₀, H₂⟩ := exists_forall_isTested_bounds (G := G) hr hG L
  refine ⟨e₀, R₀, fun K hK he hR₂ => ?_⟩
  obtain ⟨c₁, C₁, δ, hc₁, hC₁, hδ, H₃⟩ := H₁ K hK he hR₂
  have hC₀0 : 0 < C₀ := one_pos.trans_le hC₀
  set T : ℝ := 5 + 5 / 2 * (L : ℝ) ^ 2 + 5 / 2 * C₀ with hT0
  have hT : 0 < T := by positivity
  refine ⟨min (min 1 (min c₁ c₂ / T)) (1 / (8 * C₁ * T)), δ, 5 / 2 * C₀ + C₁ * T, lt_min (lt_min one_pos (div_pos (lt_min hc₁ hc₂) hT)) (by positivity), hδ, ?_⟩
  intro O hO hO1 hOC hOδ C eMc heMc H hP hF n hk ℓ σ hLR Vn V heM₁ W ε hnum hpass hreg
  obtain rfl := hF.L_eq
  have hO₁ : O.c₈ ≤ 1 := hO.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hO₂ : O.c₈ * T ≤ min c₁ c₂ := (le_div_iff₀ hT).1 (hO.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hO₃ : O.c₈ * (8 * C₁ * T) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hO.trans (min_le_right _ _))
  have hTest := isTested_of_ne_zero hP hnum hpass.1 hpass.2
  have hnew := isRegularData_afterStep hP hF hnum hpass.1 hreg
  have hκs := hnum.κs_le
  have hκ0 := hnum.κs_pos
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6, -, -⟩ := hnum.real
  obtain ⟨hε1, hε2⟩ := hreg.toOldTestsParams.real hnum
  have hεc := hreg.le_c₈
  have hWΩ := hreg.enlarge_subset
  have hεn : H.ε n = ENNReal.ofReal (H.ε n).toReal := (ENNReal.ofReal_toReal hnum.ε_ne_top).symm
  have h50 := hnum.fifty_le_R
  have hXu : (C.s (n + 1) hk).IsUnion (ℓ.stepTestRegion σ.region) := (isUnion_unionSites _).of_dvd (C.s_side_dvd_r hk)
  have hε0 : 0 < ε := hn1.trans_le hε1
  obtain ⟨hx1, hx2, -⟩ := O.exp_mul_le_of_tailBound le_rfl hOδ hO1 hε0.le hε2
  have hP2 := fun {p} hp {x} hx hxX => (plaqDev_stepAverage_le_of_ne_zero (r := r) hP hF hnum hXu hpass.1 (p := p) hp (x := x) hx hxX)
  have hmean := hnum.usesMean
  set q := (H.ε n).toReal with hq
  set q' := (H.ε (n + 1)).toReal with hq'
  set ϑ := (H.ϑ n).toReal with hϑ
  clear_value q q' ϑ
  have hq'0 : 0 < q' := by linarith only [hn1, hn2]
  have hL9 : (9 : ℝ) ≤ (C.L : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
    calc (9 : ℝ) = 3 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 2
  have hc0 := O.c₈_pos
  have hϑc : ϑ ≤ 1 / 2 * O.c₈ := hn5.trans ((mul_le_of_le_one_left hn1.le hO₁).trans (by linarith only [hn6]))
  have hTc : O.c₈ * T = 5 * O.c₈ + 5 / 2 * ((C.L : ℝ) ^ 2 * O.c₈) + 5 / 2 * (C₀ * O.c₈) := by rw [hT0]; ring
  have hc₈L : 0 ≤ (C.L : ℝ) ^ 2 * O.c₈ := by positivity
  have hc₈C : 0 ≤ C₀ * O.c₈ := by positivity
  have hC₀ϑ : C₀ * ϑ ≤ C₀ * (1 / 2 * O.c₈) := mul_le_mul_of_nonneg_left hϑc hC₀0.le
  -- the numbers of the comparison
  have ha0 : 0 ≤ 5 / 4 * q' := by positivity
  have hac : 5 / 4 * q' ≤ min c₁ c₂ := by linarith only [hO₂, hTc, hc₈L, hc₈C, hn3, hn6, hc0]
  have ht0 : 0 ≤ 5 / 4 * (2 * ϑ) := by positivity
  have htc : 5 / 4 * (2 * ϑ) ≤ min c₁ c₂ := by linarith only [hO₂, hTc, hc₈L, hc₈C, hϑc, hc0]
  have hs0 : 0 ≤ C₀ * (5 / 4 * (2 * ϑ)) := by positivity
  have hsc : C₀ * (5 / 4 * (2 * ϑ)) ≤ min c₁ c₂ := by linarith only [hO₂, hTc, hc₈L, hc₈C, hC₀ϑ, hc0]
  have hb : H.newDataConstant ε ≤ 5 / 2 * ((C.L : ℝ) ^ 2 * ε) := by
    rw [HistoryTests.newDataConstant]
    have h1 := mul_le_mul_of_nonneg_right hκs (by positivity : 0 ≤ (C.L : ℝ) ^ 2 * ε)
    linarith only [h1]
  have hb0 : 0 ≤ H.newDataConstant ε := by rw [HistoryTests.newDataConstant]; positivity
  have hbc : H.newDataConstant ε ≤ min c₁ c₂ := by
    have h1 := mul_le_mul_of_nonneg_left hεc (by positivity : 0 ≤ (C.L : ℝ) ^ 2)
    linarith only [hO₂, hTc, hb, h1, hc₈C, hc0]
  have hqb : 2 * ((1 + H.κs) * q') ≤ H.newDataConstant ε := by
    rw [HistoryTests.newDataConstant]
    have h1 : q' ≤ (C.L : ℝ) ^ 2 * ε := hn3.trans (mul_le_mul (by linarith only [hL9]) hε1 hn1.le (by positivity))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (1 + H.κs))
    linarith only [h2]
  set x := Real.exp (-δ * (C.M₂ * C.R (n + 1))) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hE : C₁ * (5 / 4 * (2 * ϑ) + x * (H.newDataConstant ε + 5 / 4 * (2 * ϑ) + C₀ * (5 / 4 * (2 * ϑ)))) ≤ C₁ * T * ϑ := by
    rw [mul_assoc C₁]
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    have h1 := mul_le_mul_of_nonneg_left hb hx0.le
    have h2 := mul_le_mul_of_nonneg_left hx2 (by positivity : 0 ≤ (C.L : ℝ) ^ 2)
    have h3 := mul_le_mul_of_nonneg_right hx1 ht0
    have h4 := mul_le_mul_of_nonneg_right hx1 hs0
    have h5 : T * ϑ = 5 * ϑ + 5 / 2 * ((C.L : ℝ) ^ 2 * ϑ) + 5 / 2 * (C₀ * ϑ) := by rw [hT0]; ring
    linarith only [h1, h2, h3, h4, h5]
  -- the objects of the step
  obtain ⟨P, κs, εH, ϑH, 𝔱⟩ := H
  obtain rfl : P = _ := hP
  obtain rfl : 𝔱 = TransportRule.mean C.toScales hr hG := hmean
  obtain ⟨-, hB₂, hB₃⟩ := H₂ hK hF (by omega : 20 ≤ C.R (n + 1)) hXu ha0 (hac.trans (min_le_right _ _)) ht0 (htc.trans (min_le_right _ _)) hTest
  have hVn : Data.afterStep hr n hk V Vn n = Vn := (Data.afterStep_of_ne_succ (by omega)).trans (Function.update_self ..)
  have hVs : Data.afterStep hr n hk V Vn (n + 1) = stepAverage C.toScales hr n hk Vn := Data.afterStep_succ
  have hΩtop : (ℓ.step σ hLR).toDomainSeq.Ω (n + 1) = (C.r (n + 1) hk).unionSites (σ.region : Finset _) := ℓ.step_Ω_succ σ hLR
  have hΩu : (C.s (n + 1) hk).IsUnion ((C.r (n + 1) hk).unionSites (σ.region : Finset _)) := (isUnion_unionSites _).of_dvd (C.s_side_dvd_r hk)
  have hΩE : ∀ c : (C.s (n + 1) hk).Idx, (C.s (n + 1) hk).sites c ⊆ (C.r (n + 1) hk).unionSites (σ.region : Finset _) → ∀ l ≤ 6,
      cubeSupport C (n + 1) hk c l ⊆ (C.r (n + 1) hk).unionSites (enlarge (σ.region : Finset _)) := fun c hc l hl => cubeSupport_subset_unionSites_enlarge_of_subset hc hl
  have hEX : (C.r (n + 1) hk).unionSites (enlarge (σ.region : Finset _)) ⊆ ℓ.stepTestRegion σ.region := unionSites_mono (subset_enlarge _)
  have hEΩ : (C.r (n + 1) hk).unionSites (enlarge (σ.region : Finset _)) ⊆ (ℓ.step σ hLR).toDomainSeq.Ω n := by
    have h1 : (ℓ.step σ hLR).toDomainSeq.Ω n = ℓ.toDomainSeq.Ω n := ℓ.step_Ω_of_ne σ hLR (by omega)
    rw [h1]
    obtain ⟨P, -, Q, -, hPQ⟩ := Label.mem_newRegions.1 σ.region.2
    rw [← hPQ]
    exact (ℓ.unionSites_enlarge_newΩ_subset_Λ hk (P := P) (Q := Q)).trans (ℓ.Λ_subset_Ω n)
  have hinn : ∀ c : (C.s (n + 1) hk).Idx, (C.s (n + 1) hk).sites c ⊆ (C.r (n + 1) hk).unionSites (σ.region : Finset _) → c ∈ (C.s (n + 1) hk).inner (ℓ.stepTestRegion σ.region) :=
    fun c hc => mem_inner.2 (hc.trans (ℓ.unionSites_region_subset_stepTestRegion σ.region))
  have hcomp : ∀ c : (C.s (n + 1) hk).Idx, (C.s (n + 1) hk).sites c ⊆ (C.r (n + 1) hk).unionSites (σ.region : Finset _) → _ := fun c hc =>
    H₃ hF (heMc := heMc) (n := n) (hk := hk) (by omega) (D := (ℓ.step σ hLR).toDomainSeq) (by have := hF.le_eM₂; have := C.eM₂_add_two_le; omega) le_rfl
      ((ℓ.step σ hLR).Ω_of_lt (n + 2) (by omega)) W (Vd := Data.afterStep hr n hk V Vn) (by rw [hVn, hVs]) c ((hΩE c hc 2 (by norm_num)).trans hEΩ) ((hΩE c hc 2 (by norm_num)).trans hWΩ)
      ha0 ht0 (htc.trans (min_le_left _ _)) hb0 (hbc.trans (min_le_left _ _)) hs0 (hsc.trans (min_le_left _ _)) (by rw [hVn]; exact hTest c (hinn c hc))
      (fun p hp hpc => by
        have hy : (C.cells (n + 1) hk).centre p.1 ∈ plaqCornerSites (n + 1) hk p := by simp [plaqCornerSites]
        rw [hVs]
        exact (hP2 hp hy (hEX (hΩE c hc 4 (by norm_num) (hpc hy)))).trans hqb)
      hnew (fun z hz => by rw [hVn]; exact hB₂ z (hEX (hΩE c hc 2 (by norm_num) hz))) rfl
  constructor
  · intro y μ ν hy
    rcases eq_or_ne μ ν with rfl | hμν
    · have h0 : (plaqDev (HistoryTests.stepMinimiser ⟨K.cubeTestParams hr hG C eMc heMc, κs, εH, ϑH, TransportRule.mean C.toScales hr hG⟩ ℓ σ hLR W.sites V Vn) (y, μ, μ) : ℝ) = 0 := by
        rw [coe_plaqDev, LatticePaths.plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      rw [h0]
      have := K.B₃_pos
      positivity
    have hyy : y ∈ plaqCorners y μ ν := by simp [plaqCorners]
    have hyΩ : y ∈ (C.r (n + 1) hk).unionSites (σ.region : Finset _) := hΩtop ▸ hy hyy
    refine ((hcomp _ (hΩu y hyΩ)).1 y μ ν (Finset.subset_inter (plaqCorners_subset_cubeSupport (by omega) hμν hyy) hy)).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    refine (add_le_add le_rfl hE).trans ?_
    have h1 := mul_le_mul_of_nonneg_left hn5 (by positivity : 0 ≤ C₁ * T)
    have h2 := mul_le_mul_of_nonneg_right hO₃ hn1.le
    have h3 := mul_le_mul_of_nonneg_right K.one_le_B₃ hq'0.le
    linarith only [h1, h2, h3, hn2, hq'0]
  · intro b hbs
    obtain ⟨w, hw, hwb⟩ : ∃ w ∈ (C.r (n + 1) hk).unionSites (σ.region : Finset _), (C.cells n hk.le).centre b.2 = w ∨ (C.cells n hk.le).centre (b.2 + unit _ b.1) = w := by
      rcases CubeSystem.mem_stepBonds.1 hbs with h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
    have hwc := sites_subset_cubeSupport (n + 1) hk ((C.s (n + 1) hk).cubeOf w) 0 (mem_sites_cubeOf w)
    have hbW : b ∈ C.bondsWithin n hk.le (cubeSupport C (n + 1) hk ((C.s (n + 1) hk).cubeOf w) 1) :=
      bondsMeeting_cubeSupport_subset (by omega) _ 0 (Scales.mem_bondsMeeting.2 (hwb.imp (fun h => by rw [h]; exact hwc) fun h => by rw [h]; exact hwc))
    have h1 := hB₃ _ (hinn _ (hΩu w hw)) b hbW
    have h2 := (hcomp _ (hΩu w hw)).2 b hbW
    rw [hVs] at h2
    rw [hεn, ← ENNReal.ofReal_mul O.C₁₂_nonneg, bondDeviation_le_ofReal_iff_norm_sub_le (mul_nonneg O.C₁₂_nonneg hn1.le)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 ((norm_sub_rev _ _).trans_le (h2.trans hE))).trans ?_)
    have h3 : ϑ ≤ q := hn5.trans (mul_le_of_le_one_left hn1.le hO₁)
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 5 / 2 * C₀ + C₁ * T)
    have h5 := mul_le_mul_of_nonneg_right hOC hn1.le
    linarith only [h4, h5]

/-- **`lem:old-tests`(iii)** (Core): the averages of the minimal configuration of the step near a cube well inside the new region. -/
theorem exists_oldTests_inside [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∃ c δ C' : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ O : OldTestsConstants, O.c₈ ≤ c → 1 ≤ O.C₁₂ → C' ≤ O.C₁₂ → O.δ₂ ≤ 4 * δ → ∀ {C : CubeSystem} {eMc : ℕ} {heMc : eMc ≤ C.mT} {H : HistoryTests C G},
      H.cubeTest = K.cubeTestParams hr hG C eMc heMc → K.FitsCubes C eMc → ∀ {n : ℕ} {hk : n < C.k} {ℓ : Label C n} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
      {Vn : GField G (C.cellNum n)} {V : Data G C.toScales} {heM₁ : K.eM₁ ≤ C.mT + C.k} {W : (ℓ.step σ hLR).toDomainSeq.Support K.eM₁ heM₁ K.R₂} {ε : ℝ},
      H.OldTestsNumbers O n → H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0 → H.OldTestsNewRegular O ℓ σ hLR Vn V W ε →
      ∀ c : (C.s (n + 1) hk).Idx, cubeSupport C (n + 1) hk c 4 ⊆ (C.r (n + 1) hk).unionSites σ.region → ∀ b ∈ deviationBonds n hk c,
        bondDeviation (H.stepEvaluationField ℓ σ hLR W.sites V Vn) (H.cubeTest.cubeReferenceField H.𝔱 n hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn)) b ≤
          ENNReal.ofReal (O.tailBound C (n + 1) * ε) := by
  obtain ⟨e₀, R₀, H₁⟩ := exists_step_sub_cubeField_le_inside (G := G) hr hG L
  refine ⟨e₀, R₀, fun K hK he hR₂ => ?_⟩
  obtain ⟨c₁, C₁, δ, hc₁, hC₁, hδ, H₃⟩ := H₁ K hK he hR₂
  have hL0 : 0 < 5 / 2 * (L : ℝ) ^ 2 + 1 := by positivity
  refine ⟨c₁ / (5 / 2 * (L : ℝ) ^ 2 + 1), δ, C₁ * (5 / 2 * (L : ℝ) ^ 2), by positivity, hδ, ?_⟩
  intro O hO hO1 hOC hOδ C eMc heMc H hP hF n hk ℓ σ hLR Vn V heM₁ W ε hnum hpass hreg c hc b hbs
  obtain rfl := hF.L_eq
  have hO₂ : O.c₈ * (5 / 2 * (C.L : ℝ) ^ 2 + 1) ≤ c₁ := (le_div_iff₀ hL0).1 hO
  have hnew := hreg.isRegularData
  have hκs := hnum.κs_le
  have hκ0 := hnum.κs_pos
  obtain ⟨hn1, hn2, hn3, -, -, -, -, -⟩ := hnum.real
  obtain ⟨hε1, hε2⟩ := hreg.toOldTestsParams.real hnum
  have hεc := hreg.le_c₈
  have h50 := hnum.fifty_le_R
  have hXu : (C.s (n + 1) hk).IsUnion (ℓ.stepTestRegion σ.region) := (isUnion_unionSites _).of_dvd (C.s_side_dvd_r hk)
  have hε0 : 0 < ε := hn1.trans_le hε1
  obtain ⟨-, -, hx3⟩ := O.exp_mul_le_of_tailBound le_rfl hOδ hO1 hε0.le hε2
  have hP2 := fun {p} hp {x} hx hxX => (plaqDev_stepAverage_le_of_ne_zero (r := r) hP hF hnum hXu hpass (p := p) hp (x := x) hx hxX)
  have hmean := hnum.usesMean
  set q := (H.ε n).toReal with hq
  set q' := (H.ε (n + 1)).toReal with hq'
  clear_value q q'
  have hL9 : (9 : ℝ) ≤ (C.L : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ C.L := by exact_mod_cast C.three_le_L
    calc (9 : ℝ) = 3 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 2
  have hb : H.newDataConstant ε ≤ 5 / 2 * ((C.L : ℝ) ^ 2 * ε) := by
    rw [HistoryTests.newDataConstant]
    have h1 := mul_le_mul_of_nonneg_right hκs (by positivity : 0 ≤ (C.L : ℝ) ^ 2 * ε)
    linarith only [h1]
  have hb0 : 0 ≤ H.newDataConstant ε := by rw [HistoryTests.newDataConstant]; positivity
  have hbc : H.newDataConstant ε ≤ c₁ := by
    have h1 := mul_le_mul_of_nonneg_left hεc (by positivity : 0 ≤ (C.L : ℝ) ^ 2)
    linarith only [hO₂, hb, h1, O.c₈_pos]
  have hqb : 2 * ((1 + H.κs) * q') ≤ H.newDataConstant ε := by
    rw [HistoryTests.newDataConstant]
    have h1 : q' ≤ (C.L : ℝ) ^ 2 * ε := hn3.trans (mul_le_mul (by linarith only [hL9]) hε1 hn1.le (by positivity))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (1 + H.κs))
    linarith only [h2]
  set x := Real.exp (-δ * (C.M₂ * C.R (n + 1))) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hE : C₁ * (x * H.newDataConstant ε) ≤ O.tailBound C (n + 1) * ε := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hx0.le) hC₁.le
    have h2 := mul_le_mul_of_nonneg_right hOC (by positivity : 0 ≤ x * ε)
    linarith only [h1, h2, hx3]
  obtain ⟨P, κs, εH, ϑH, 𝔱⟩ := H
  obtain rfl : P = _ := hP
  obtain rfl : 𝔱 = TransportRule.mean C.toScales hr hG := hmean
  have hVs : Data.afterStep hr n hk V Vn (n + 1) = stepAverage C.toScales hr n hk Vn := Data.afterStep_succ
  have hΩtop : (ℓ.step σ hLR).toDomainSeq.Ω (n + 1) = (C.r (n + 1) hk).unionSites (σ.region : Finset _) := ℓ.step_Ω_succ σ hLR
  have h1 := H₃ hF (heMc := heMc) (n := n) (hk := hk) (by omega) (D := (ℓ.step σ hLR).toDomainSeq) (by have := hF.le_eM₂; have := C.eM₂_add_two_le; omega)
    ((ℓ.step σ hLR).Ω_of_lt (n + 2) (by omega)) W (Vd := Data.afterStep hr n hk V Vn) c (by rw [hΩtop]; exact hc) hb0 hbc
    (fun p hp hpc => by
      have hy : (C.cells (n + 1) hk).centre p.1 ∈ plaqCornerSites (n + 1) hk p := by simp [plaqCornerSites]
      rw [hVs]
      exact (hP2 hp hy (ℓ.unionSites_region_subset_stepTestRegion σ.region (hc (hpc hy)))).trans hqb)
    hnew rfl b (bondsMeeting_cubeSupport_subset (by omega) c 2 (Scales.mem_stepStarBonds.1 hbs).1)
  rw [hVs] at h1
  rw [bondDeviation_le_ofReal_iff_norm_sub_le ((mul_nonneg hC₁.le (mul_nonneg hx0.le hb0)).trans hE), CubeTestParams.cubeReferenceField_eq_fieldAverage]
  exact h1.trans hE

/-- **`lem:old-tests`** (Core), with `C₁₂ > 0`. -/
theorem exists_oldTests [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc →
      ∃ O : OldTestsConstants, 0 < O.C₁₂ ∧ K.IsOldTestsConstants hr hG eMc O := by
  obtain ⟨e₁, R₁, H₁⟩ := exists_oldTests_plaquettes (G := G) hr hG L
  obtain ⟨e₂, R₂, H₂⟩ := exists_oldTests_minimiser (G := G) hr hG L
  obtain ⟨e₃, R₃, H₃⟩ := exists_oldTests_inside (G := G) hr hG L
  refine ⟨max e₁ (max e₂ e₃), max R₁ (max R₂ R₃), fun K hK he hR => ⟨K.R₂ * K.M₁, fun eMc heM => ?_⟩⟩
  obtain ⟨c₁, δ₁, hc₁, hδ₁, F₁⟩ := H₁ K hK ((le_max_left _ _).trans he) ((le_max_left _ _).trans hR)
  obtain ⟨c₂, δ₂, C₂, hc₂, hδ₂, F₂⟩ := H₂ K hK (((le_max_left _ _).trans (le_max_right _ _)).trans he) (((le_max_left _ _).trans (le_max_right _ _)).trans hR)
  obtain ⟨c₃, δ₃, C₃, hc₃, hδ₃, F₃⟩ := H₃ K hK (((le_max_right _ _).trans (le_max_right _ _)).trans he) (((le_max_right _ _).trans (le_max_right _ _)).trans hR)
  have hC1 : (1 : ℝ) ≤ max 1 (max C₂ C₃) := le_max_left _ _
  set O : OldTestsConstants := ⟨min c₁ (min c₂ c₃), max 1 (max C₂ C₃), min δ₁ (min δ₂ δ₃), lt_min hc₁ (lt_min hc₂ hc₃), zero_le_one.trans hC1, lt_min hδ₁ (lt_min hδ₂ hδ₃)⟩ with hO
  have hd1 : O.δ₂ ≤ 4 * δ₁ := (min_le_left _ _).trans (by linarith only [hδ₁])
  have hd2 : O.δ₂ ≤ 4 * δ₂ := ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith only [hδ₂])
  have hd3 : O.δ₂ ≤ 4 * δ₃ := ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith only [hδ₃])
  have hk1 : O.c₈ ≤ c₁ := min_le_left _ _
  have hk2 : O.c₈ ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hk3 : O.c₈ ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hm2 : C₂ ≤ O.C₁₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hm3 : C₃ ≤ O.C₁₂ := (le_max_right _ _).trans (le_max_right _ _)
  clear_value O
  have hO1 : 1 ≤ O.C₁₂ := by rw [hO]; exact hC1
  refine ⟨O, one_pos.trans_le hO1, fun C H hL heMc hP => ?_⟩
  have hF : ∀ {n : ℕ}, H.OldTestsNumbers O n → K.FitsCubes C eMc := fun hnum =>
    { L_eq := hL
      mul_le := heM.trans (Nat.lt_pow_self (by have := C.three_le_L; omega)).le
      le_eM₂ := by have h := hnum.eMc_le_eM₂; rw [hP] at h; exact h }
  exact
    { plaquetteTest_le := fun n hk ℓ σ Vn hnum hT => (F₁ O hk1 hO1 hd1 hP (hF hnum) hnum hT).1
      transport_lt := fun n hk ℓ σ Vn hnum hT => (F₁ O hk1 hO1 hd1 hP (hF hnum) hnum hT).2
      isRegularData := fun n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg => isRegularData_afterStep hP (hF hnum) hnum hT hreg
      hasSmallPlaquettes := fun n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg => (F₂ O hk2 hO1 hm2 hd2 hP (hF hnum) hnum hT hreg).1
      bondDeviation_le := fun n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg => (F₂ O hk2 hO1 hm2 hd2 hP (hF hnum) hnum hT hreg).2
      bondDeviation_cubeReferenceField_le := fun n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg => F₃ O hk3 hO1 hm3 hd3 hP (hF hnum) hnum hT hreg }

end MinimiserConstants

end CoreLean.WilsonLoop

end
