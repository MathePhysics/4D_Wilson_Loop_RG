module

public import CoreLean.P3B10

@[expose] public section

/-! # `lem:layer-pair`(i), P3B13a: the region of a layer bond, and the data in `G`

* `layer_bond_region`: on a support `W` with the collar, the region of a bond of the layer `d + 1` (the two blocks of
  order `d + 1` of its ends) lies in `W ∩ Ω_d` (as in `supported_deviation`).
* `layerData_mem`: if the plaquettes of a `G`-valued field `U` on `W ∩ Ω_i` are at most `α₀(a₀/a_i)²` with `L²α₀`
  small, then its data `M^j(U)(c)` lie in `G` at every layer bond `c` (`retained_regional_chart`: the averages agree
  with the `G`-valued chart levels on the region). -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  RetainedGauge RetainedInteriorStraddling RelativeAverage AxialReference LatticePaths
  RegularAverages BlockPaths LatticeKappa RetainedInteriorParentChain Metric
  RetainedStraddlingRegularity RetainedRegionalRegularAverages RetainedAxialSmallness WalkLocal
  AxialStraightLattice BoxGeometry RetainedCloseTransports LevelsBridge AverageHolo PairConcrete
  RetainedSmallField BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- **The region of a layer bond lies in `W ∩ Ω_d`.** -/
theorem layer_bond_region (T : SeqDom) (W : Set Fine[T]) (hW : SupportCollar T W)
    (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM) {d : ℕ} (hjk : d + 1 ≤ T.k) (μ : Fin 4) (y : Level[T, d + 1])
    {a : Bool} (haΩ : levelPoint T (d + 1) (if a then y + unit _ μ else y) ∈ T.Ω (d + 1))
    (x : Fin 4 → ℤ) (hx : Rg (hS T) (d + 1) μ 0 x) :
    img (hS T) (baseOf (hS T) T.mT T.k (fun σ => (y σ).val) (d + 1) 0) 0 x ∈ T.ef ⁻¹' T.Ω d ∩ W := by
  have hsp : sp T.L T.k (d + 1) = T.L * sp T.L T.k d := by
    simp only [Lattices.sp, pow_succ]; ring
  have hspd := Lattices.sp_pos (k := T.k) T.Lpos d
  have hRMr : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hLpos : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hdist := bond_region_distance T hjk μ y x hx a
  set s := img (hS T) (baseOf (hS T) T.mT T.k (fun σ => (y σ).val) (d + 1) 0) 0 x
  have hsΩ : T.ef s ∈ T.Ω d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd
    · rw [hd0, T.Ω_zero]; trivial
    · by_contra hns
      have hk : d < T.k := by omega
      have hsep := T.sep d hd hk ⟨_, hns⟩ ⟨_, haΩ⟩
      have h2 := setDist_le (show T.ef s ∈ (T.Ω d)ᶜ from hns) haΩ
      have h3 : 3 / 2 * sp T.L T.k (d + 1) < ((T.R * T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k d := by
        rw [hsp]; nlinarith
      linarith
  refine ⟨hsΩ, ?_⟩
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    refine hW s _ haΩ (hdist.trans ?_)
    have := Lattices.sp_pos (k := T.k) T.Lpos 1
    linarith
  · refine hW s (T.ef s) (T.Ω_anti (by omega) hsΩ) ?_
    rw [dist_self]
    exact mul_nonneg (by norm_num) (Lattices.sp_pos T.Lpos _).le

/-- **The data are in `G`** (see the module documentation). -/
theorem layerData_mem [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : SeqDom), hS T = h → ∀ (W : Set Fine[T]), SupportCollar T W →
      2 * T.L ≤ T.R * T.L ^ T.mM → ∀ (U : Cfg[T]), LatticeKappa.IsGField G U → ∀ α₀ : ℝ, 0 ≤ α₀ →
      (T.L : ℝ) ^ 2 * α₀ ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ W) μ ν x →
        hs ((plaq U μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2) →
      ∀ cb : LBond T, layerData T U cb ∈ G.carrier := by
  classical
  obtain ⟨ε, hε, hChart⟩ := retained_regional_chart G hGc h hh
  refine ⟨ε, hε, ?_⟩
  intro T hTh W hW hRM U hU α₀ hα₀ hαc hPl cb
  subst hTh
  obtain ⟨⟨j, p, μ⟩, hLB⟩ := cb
  have hjk : j ≤ T.k := hLB.1
  let y : Level[T, j] := crd T j p
  have hyp : levelPoint T j y = p := RetainedGauge.levelPoint_crd T hjk hLB.2.1
  change averaged T U j μ y ∈ G.carrier
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · subst hj0
    exact hU μ y
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by omega⟩
  have hLpos : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  let K : ℝ := (((2 * hS T + 1 : ℕ) : ℝ) ^ 2)⁻¹
  have hK : K = (((T.L : ℝ)) ^ 2)⁻¹ := by
    change (((2 * hS T + 1 : ℕ) : ℝ) ^ 2)⁻¹ = _
    rw [← L_eq]
  have hSize : ∀ l < d + 1, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l := by
    intro l hl
    have hExp : 2 ≤ T.mT + (T.k - l) := by have := T.one_le_mT; omega
    have hPow := Nat.pow_le_pow_right T.Lpos hExp
    have hL := L_eq T
    have h3 := T.three_le_L
    change 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l
    rw [nn, ← L_eq]
    nlinarith only [hL, h3, hPow]
  have hTop : baseOf (hS T) T.mT T.k (fun σ => (y σ).val) (d + 1) (d + 1) = y := by
    funext σ
    simp [baseOf]
  have hyq : levelPoint T (d + 1) (y + unit _ μ) = T.bend (d + 1) p μ := by
    rw [levelPoint_step T hjk, hyp, SFBounds.bend_eq_step]
  obtain ⟨a, haΩ⟩ : ∃ a : Bool, levelPoint T (d + 1) (if a then y + unit _ μ else y) ∈ T.Ω (d + 1) := by
    rcases hLB.2.2.1 with h0 | h1
    · exact ⟨false, by simpa [hyp] using h0⟩
    · refine ⟨true, ?_⟩
      simp only [ite_true]
      rw [hyq, SFBounds.bend_eq_step]
      exact h1
  let base := baseOf (hS T) T.mT T.k (fun σ => (y σ).val) (d + 1)
  have hRegion := layer_bond_region T W hW hRM hjk μ y haΩ
  have hShift0 (x : Fin 4 → ℤ) (σ : Fin 4) : img (hS T) (base 0) 0 (x + Pi.single σ 1) =
      img (hS T) (base 0) 0 x + unit _ σ := by
    simpa only [pow_zero, one_smul] using (img_unit (base 0) (AxialRegular.lat_zero' x) σ).symm
  have hScale : (T.L : ℝ) ^ 2 * α₀ * K ^ (d + 1) = α₀ * (a0 T / sp T.L T.k d) ^ 2 := by
    have hCancel : (T.L : ℝ) ^ 2 * K = 1 := by
      rw [hK, mul_inv_cancel₀ (pow_ne_zero 2 hLpos.ne')]
    rw [CoreLean.RetainedStraddlingRegularity.fine_ratio_sq T d, ← hK, pow_succ]
    calc (T.L : ℝ) ^ 2 * α₀ * (K ^ d * K) = α₀ * K ^ d * ((T.L : ℝ) ^ 2 * K) := by ring
      _ = α₀ * K ^ d := by rw [hCancel, mul_one]
  have hPlR : ∀ ν' κ x, Lat (Lz (hS T)) 0 x → Rq (hS T) (d + 1) μ μ 0 x →
      Rq (hS T) (d + 1) μ μ 0 (x + Pi.single ν' 1) → Rq (hS T) (d + 1) μ μ 0 (x + Pi.single κ 1) →
      Rq (hS T) (d + 1) μ μ 0 (x + Pi.single ν' 1 + Pi.single κ 1) →
      hs (((plaq U ν' κ (img (hS T) (base 0) 0 x) : Matˣ) : Mat) - 1) ≤
        ((T.L : ℝ) ^ 2 * α₀) * ((((2 * hS T + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ (d + 1) := by
    intro ν' κ x _ r₀ r₁ r₂ r₃
    by_cases hνκ : ν' = κ
    · subst κ
      rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      have : (0 : ℝ) ≤ K := by positivity
      positivity
    · change _ ≤ (T.L : ℝ) ^ 2 * α₀ * K ^ (d + 1)
      rw [hScale]
      apply hPl d ν' κ _ hνκ
      refine ⟨hRegion x r₀, ?_, ?_, ?_⟩
      · rw [← hShift0 x ν']; exact hRegion _ r₁
      · rw [← hShift0 x κ]; exact hRegion _ r₂
      · rw [← hShift0 x ν', ← hShift0 (x + Pi.single ν' 1) κ]; exact hRegion _ r₃
  obtain ⟨hAgree, -⟩ := hChart T.mT T.k (d + 1) μ μ hjk hSize (fun σ => (y σ).val) U
    ((T.L : ℝ) ^ 2 * α₀) hU (by positivity) hαc hPlR
  have hPow : 0 ≤ Lz (hS T) ^ (d + 1) := pow_nonneg (Lz_pos _).le _
  have hLat : Lat (Lz (hS T)) (d + 1) (0 : Fin 4 → ℤ) := fun σ => dvd_zero _
  have hZero : Rq (hS T) (d + 1) μ μ (d + 1) (0 : Fin 4 → ℤ) := by
    intro ν
    change -Hw (hS T) (d + 1) (d + 1) ≤ 0 ∧
      (0 : ℤ) ≤ (if ν = μ ∨ ν = μ then Lz (hS T) ^ (d + 1) else 0) + Hw (hS T) (d + 1) (d + 1)
    rw [Hw_self]
    split_ifs <;> simp [hPow]
  have hEnd : Rq (hS T) (d + 1) μ μ (d + 1) (0 + Lz (hS T) ^ (d + 1) • Pi.single μ 1) := by
    intro ν
    change -Hw (hS T) (d + 1) (d + 1) ≤ (0 + Lz (hS T) ^ (d + 1) • Pi.single μ 1 : Fin 4 → ℤ) ν ∧
      (0 + Lz (hS T) ^ (d + 1) • Pi.single μ 1 : Fin 4 → ℤ) ν ≤
        (if ν = μ ∨ ν = μ then Lz (hS T) ^ (d + 1) else 0) + Hw (hS T) (d + 1) (d + 1)
    rw [Hw_self]
    by_cases hν : ν = μ
    · subst ν
      simp [hPow]
    · simp [hν]
  have hA := hAgree (d + 1) le_rfl μ 0 hLat hZero hEnd
  have he : img (hS T) (base (d + 1)) (d + 1) 0 = y := by
    have hz0 : qt (hS T) (d + 1) 0 = 0 := by funext σ; simp [qt]
    rw [img, hz0, ofs_zero]
    exact hTop
  rw [he] at hA
  change Mpow (hS T) T.mT T.k (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U (d + 1) μ y ∈ G.carrier
  rw [hA]
  exact chartLevels_real hGc (hS T) T.mT T.k U hU (d + 1) μ y

end

end CoreLean.RetainedVariational
