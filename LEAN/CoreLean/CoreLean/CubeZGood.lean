module

public import CoreLean.CubeMeanCharts
public import CoreLean.UnitFormCov
public import CoreLean.RetainedUnitLatticeInverse

@[expose] public section

/-! # `prop:cube-gauge`, CG9b-2: the averages of `e^{ia₀𝔥}` lie in the charts of the mean

The step (1) of the re-derivation in `FINDINGS.md` ("prop:cube-gauge(iii) — two unverified steps"): at a point `y` of
`T^{(j+1)}` in `Ω_{j+1}`, the transports of the average `M^j(e^{ia₀𝔥})` from `L^jy` lie in the domain of `Log` with
exponents of norm less than `1/1024` (`GoodAt`) when `‖𝔥‖_{∞,*}` is small.

The cone conditions of `goodAt_small` are read on the box `⋃_{z ∈ Δ'(L^jy)} Bʲ(z)`, the sites within
`(3h + 1)a_j + ½a_j < 2a_{j+1}` of `y` (`dist_levelPoint`, `levelPoint_up`). For `1 ≤ j` the separation
`setDist(Ω_jᶜ, Ω_{j+1}) > RMa_j ≥ 2La_j` puts the box into `Ω_j` (`box_mem_Ω`), where the layer of every site is at least
`j`, so that `a_j ≤ a(x) = a₀L^{j(x)}`. There `a_j‖a₀^{−1}·a₀𝔥‖ ≤ a(x)‖𝔥(x)‖ ≤ ‖𝔥‖_{∞,*}` and
`a_j²‖∇𝔥(x)‖ ≤ a(x)²‖∇𝔥(x)‖ ≤ ‖𝔥‖_{∞,*}` (`le_landauValueNorm`), which is `SmallWith` at the level `j` on the box with
the trivial real part (`smallWith_of_landau`), so that `goodAt_small` applies (`cube_Z_goodAt`).
* `box_mem_Ω`, `smallWith_of_landau`, `cube_Z_goodAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  LatticePaths LatticeKappa RelativeAverage RegularAverages BlockPaths AxialReference RetainedGauge RetainedUnit
  SequenceOperators PairConcrete WalkLocal Transports

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- **The box of the cone conditions at a point of `Ω_{j+1}` lies in `Ω_j`.** -/
theorem box_mem_Ω (T : SeqDom) {j : ℕ} (hj : j < T.k) (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM) (y : Level[T,j + 1])
    (hy : levelPoint T (j + 1) y ∈ T.Ω (j + 1)) :
    (⋃ z ∈ DeltaP (embedSite[T] j y) (hS T), blockN T j z) ⊆ {x | j ≤ T.toDomSeq.sc x} := by
  intro x hx
  simp only [mem_iUnion] at hx
  obtain ⟨z, hz, hxz⟩ := hx
  refine (T.toDomSeq.mem_iff x j).1 ?_
  rw [mem_toDomSeq_Ω]
  rcases Nat.eq_zero_or_pos j with h0 | hj1
  · rw [h0, T.Ω_zero]; trivial
  have hsp := Lattices.sp_pos (k := T.k) T.Lpos j
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  -- the distance of `x` from `y`
  have hd1 : dist (T.ef x) (levelPoint T j z) ≤ sp T.L T.k j / 2 := hxz
  have hd2 : dist (levelPoint T j z) (levelPoint T (j + 1) y) ≤ (3 * hS T + 1 : ℕ) * sp T.L T.k j := by
    rw [← levelPoint_up T hj y, dist_levelPoint T hj.le]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) hsp.le
  have hh : (2 * hS T + 1 : ℕ) = T.L := by
    have := L_eq T; have hodd := T.L_odd; unfold hS; omega
  have hd : dist (T.ef x) (levelPoint T (j + 1) y) < ((T.R * T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k j := by
    have h3 : ((3 * hS T + 1 : ℕ) : ℝ) + 1 / 2 < 2 * T.L := by
      have : ((2 * hS T + 1 : ℕ) : ℝ) = T.L := by exact_mod_cast hh
      push_cast at this ⊢
      have : (0 : ℝ) ≤ hS T := Nat.cast_nonneg _
      linarith
    have h4 : (2 * T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by exact_mod_cast hRM
    calc dist (T.ef x) (levelPoint T (j + 1) y)
        ≤ dist (T.ef x) (levelPoint T j z) + dist (levelPoint T j z) (levelPoint T (j + 1) y) := dist_triangle _ _ _
      _ ≤ sp T.L T.k j / 2 + (3 * hS T + 1 : ℕ) * sp T.L T.k j := add_le_add hd1 hd2
      _ = (((3 * hS T + 1 : ℕ) : ℝ) + 1 / 2) * sp T.L T.k j := by ring
      _ < 2 * T.L * sp T.L T.k j := mul_lt_mul_of_pos_right h3 hsp
      _ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k j := mul_le_mul_of_nonneg_right h4 hsp.le
  by_contra hxj
  have hsep := T.sep j hj1 hj ⟨T.ef x, hxj⟩ ⟨_, hy⟩
  have hle : setDist (T.Ω j)ᶜ (T.Ω (j + 1)) ≤ dist (T.ef x) (levelPoint T (j + 1) y) :=
    setDist_le hxj hy
  linarith

/-- `a₀L^j ≤ a(x)` at the sites of the layers `≥ j`. -/
theorem spacing_le_of_sc (T : SeqDom) {j : ℕ} {x : Site (SequenceAverages.N0 T)} (hx : j ≤ T.toDomSeq.sc x) :
    a0 T * (T.L : ℝ) ^ j ≤ vectorBlockSpacing T x := by
  unfold vectorBlockSpacing
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hx) (a0_pos T).le

/-- **`SmallWith` at the level `j` on the layers `≥ j` from `‖𝔥‖_{∞,*}`**, with the trivial real part. -/
theorem smallWith_of_landau (G : GaugeGroup N) (hG : G.LieInput) (T : SeqDom) (j : ℕ)
    (𝔥 : Form1 N (SequenceAverages.N0 T)) (h𝔥 : ∀ μ x, 𝔥 μ x ∈ G.lieC) {β : ℝ}
    (hβ : landauFieldNorm (S := T) (fun _ _ => 1) (fun _ => 1) 𝔥 ≤ β) :
    SmallWith G T j {x | j ≤ T.toDomSeq.sc x} (fun _ _ => 1) (aC T • 𝔥) 0 (2 * β) := by
  have ha := a0_pos T
  have hLj : (0 : ℝ) ≤ (T.L : ℝ) ^ j := by positivity
  -- the value and the gradient at a site of the layers `≥ j`
  have hval : ∀ μ x, j ≤ T.toDomSeq.sc x → (T.L : ℝ) ^ j * ‖(aC T • 𝔥) μ x‖ ≤ β := fun μ x hx => by
    have h := le_landauValueNorm (S := T) (fun _ => 1) (-1) 𝔥 μ x
    rw [neg_neg, Real.rpow_one] at h
    simp only [landauSiteWeight, one_mul] at h
    have hn : ‖(aC T • 𝔥) μ x‖ = a0 T * ‖𝔥 μ x‖ := by
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    rw [hn]
    calc (T.L : ℝ) ^ j * (a0 T * ‖𝔥 μ x‖) = (a0 T * (T.L : ℝ) ^ j) * ‖𝔥 μ x‖ := by ring
      _ ≤ vectorBlockSpacing T x * ‖𝔥 μ x‖ := mul_le_mul_of_nonneg_right (spacing_le_of_sc T hx) (norm_nonneg _)
      _ ≤ _ := h
      _ ≤ landauFieldNorm (S := T) (fun _ _ => 1) (fun _ => 1) 𝔥 := le_max_left _ _
      _ ≤ β := hβ
  have hgrad : ∀ μ' ν x, j ≤ T.toDomSeq.sc x → ((T.L : ℝ) ^ j) ^ 2 *
      ‖Ad (((fun _ _ => 1) : Config N (SequenceAverages.N0 T)) μ' x) ((aC T • 𝔥) ν (x + unit _ μ')) -
        (aC T • 𝔥) ν x‖ ≤ β := fun μ' ν x hx => by
    have h := le_landauValueNorm (S := T) (fun _ => 1) (-2)
      (fun i : Fin 4 × Fin 4 => Dfw (aC T) ((fun _ _ => 1) : Config N (SequenceAverages.N0 T)) i.1 (𝔥 i.2)) (μ', ν) x
    rw [neg_neg, Real.rpow_two] at h
    simp only [landauSiteWeight, one_mul] at h
    have hD : ‖Ad (((fun _ _ => 1) : Config N (SequenceAverages.N0 T)) μ' x) ((aC T • 𝔥) ν (x + unit _ μ')) -
        (aC T • 𝔥) ν x‖ = a0 T ^ 2 * ‖Dfw (aC T) ((fun _ _ => 1) : Config N (SequenceAverages.N0 T)) μ' (𝔥 ν) x‖ := by
      unfold Dfw
      simp only [Pi.smul_apply]
      rw [Ad_smul, ← smul_sub, norm_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
      field_simp
    rw [hD]
    have hs := spacing_le_of_sc T hx
    have hs0 : 0 ≤ a0 T * (T.L : ℝ) ^ j := by positivity
    calc ((T.L : ℝ) ^ j) ^ 2 * (a0 T ^ 2 *
          ‖Dfw (aC T) ((fun _ _ => 1) : Config N (SequenceAverages.N0 T)) μ' (𝔥 ν) x‖)
        = (a0 T * (T.L : ℝ) ^ j) ^ 2 *
          ‖Dfw (aC T) ((fun _ _ => 1) : Config N (SequenceAverages.N0 T)) μ' (𝔥 ν) x‖ := by ring
      _ ≤ vectorBlockSpacing T x ^ 2 *
          ‖Dfw (aC T) ((fun _ _ => 1) : Config N (SequenceAverages.N0 T)) μ' (𝔥 ν) x‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 hs 2) (norm_nonneg _)
      _ ≤ _ := h
      _ ≤ landauFieldNorm (S := T) (fun _ _ => 1) (fun _ => 1) 𝔥 := le_max_right _ _
      _ ≤ β := hβ
  refine ⟨fun _ _ => 0, fun _ => 1, fun _ => G.carrier.one_mem, fun _ _ => G.zero_mem_lie,
    fun μ x => (G.lieCSubmodule hG).smul_mem _ (h𝔥 μ x), fun μ x _ _ => ?_, fun μ x hx _ => ?_,
    fun μ μ' ν x hx _ _ _ _ => ?_⟩
  · ext1
    simp [Config.gauge]
  · refine ⟨by simp, (hval μ x hx).trans (by linarith [(le_max_left _ _).trans hβ |>.trans' (landauValueNorm_nonneg _ _)])⟩
  · refine ⟨by simp, ?_⟩
    have h1 := hval μ x hx
    have h2 := hgrad μ' ν x hx
    linarith

/-- **The averages of `e^{ia₀𝔥}` at the points of `Ω_{j+1}` lie in the charts of the mean.** -/
theorem cube_Z_goodAt (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : SeqDom), hS T = h → (∀ l, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l) →
      2 * T.L ≤ T.R * T.L ^ T.mM →
    ∀ (𝔥 : Form1 N (SequenceAverages.N0 T)), (∀ μ x, 𝔥 μ x ∈ G.lieC) → ∀ {β : ℝ}, 0 ≤ β → 2 * β < c →
      landauFieldNorm (S := T) (fun _ _ => 1) (fun _ => 1) 𝔥 ≤ β →
    ∀ {j : ℕ}, j < T.k → ∀ y : Level[T,j + 1], levelPoint T (j + 1) y ∈ T.Ω (j + 1) →
      GoodAt (averaged T (AverageHolo.moveC (fun _ _ => 1) (aC T • 𝔥)) j) (embedSite[T] j y) (hS T) := by
  obtain ⟨c, hc, hGA⟩ := WalkFamilies.goodAt_small G hGc hN h hh
  refine ⟨c, hc, ?_⟩
  intro T hTh hlev hRM 𝔥 h𝔥 β hβ0 hβc hβ j hj y hy
  have hSW := smallWith_of_landau G hG T j 𝔥 h𝔥 hβ
  exact hGA T hTh hlev hj.le (le_refl 0) (by linarith) (by linarith) hSW _ (fun _ _ _ _ => rfl) _
    (box_mem_Ω T hj hRM y hy)

end RetainedSmallField
end CoreLean

end
