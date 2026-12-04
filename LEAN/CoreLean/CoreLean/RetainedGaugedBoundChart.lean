import CoreLean.RetainedGaugedBound
import CoreLean.RetainedAdmissibleBlockChart
import CoreLean.RetainedBlockAverageExtension

/-! The quantitative one-block chart for the gauged-move bound. -/

namespace CoreLean.RetainedGaugedBound

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  LatticePaths LatticeKappa RelativeAverage BlockPaths PairConcrete
  RetainedGauge RetainedInteriorParentChain RegularAverages AverageHolo
  NormedSpace Set AxialReference BoxGeometry LevelsBridge AxialStraightLattice
  RetainedCloseTransports AxialRegular SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "Lreal[" h "]" => (((2 * h + 1 : ℕ) : ℝ))

theorem exists_determiningChart_centre (S : SeqDom) (p : BPt S) :
    ∃ c : Fin 4 → ℤ, baseOf (hS S) S.mT S.k c p.val.1 p.val.1 =
      crd S p.val.1 p.val.2 := by
  let y := crd S p.val.1 p.val.2
  refine ⟨fun i => ((y i).val : ℤ), ?_⟩
  funext i
  simp [baseOf, y]

set_option maxHeartbeats 1000000 in
-- Restrict the two-block estimates to the actual parent cells.
/-- The coordinate chart gives the factor and transport inputs at every
physical site of a determining block. -/
theorem local_move_chart_of_admissible_levels (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (S : SeqDom) (p : BPt S) (U : Cfg[S]) (A : Forms[S]) (c : Fin 4 → ℤ)
    {α ε C₂ : ℝ} (hU : IsGField G U) (hα : 0 ≤ α) (hε : 0 ≤ ε) (hC₂ : 0 ≤ C₂)
    (hCentre : baseOf (hS S) S.mT S.k c p.val.1 p.val.1 = crd S p.val.1 p.val.2)
    (hChart : AdmissibleChartLevels G S U A p.val.1 0 c α ε)
    (hFactors : ∀ l ≤ p.val.1, ∀ x, Lat (Lz (hS S)) l x → Rg (hS S) p.val.1 0 l x →
      ∃ Z : Mat, (admissibleFactorData S .mean U (moveC U A) l).2
        (img (hS S) (baseOf (hS S) S.mT S.k c p.val.1 l) l x) = expU (Complex.I • Z) ∧
          ‖Z‖ ≤ C₂ * ε * ((S.L : ℝ) ^ (p.val.1 - l))⁻¹) :
    GaugedMoveLocalLevels G S p U (moveC U A) α ε ∧
      GaugedMoveSiteFactors S p U (moveC U A) ε C₂ := by
  let n := p.val.1
  let h := hS S
  let base := baseOf h S.mT S.k c n
  let V := VBchain h S.mT S.k G U
  let B := BchainV h S.mT S.k V A
  have hL : 1 ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hL' : ((2 * h + 1 : ℕ) : ℝ) = (S.L : ℝ) := by exact_mod_cast (L_eq S).symm
  have hVB := VBchain_mem h S.mT S.k G hGc U hU
  constructor
  · intro j hj y hy z D
    have hjk := hj.trans_le p.property.1
    have hSize := RetainedInteriorAveragesStep.level_size S hjk
    have hSize' : 4 * h + 2 ≤ nn h S.mT S.k j := (by omega : 4 * h + 2 ≤ 4 * h + 4).trans hSize
    obtain ⟨x, hx, _, hyEq⟩ := determiningBlock_img S p c hCentre
      (j + 1) (Nat.succ_le_of_lt hj) y hy
    have hz : z = img h (base j) j x := by
      change up h S.mT S.k j y = _
      rw [hyEq]
      exact up_img h S.mT S.k base j hjk (base_up h S.mT S.k c n j hj hjk) x hx.1
    have hSubset : D ⊆ boxR (img h (base j) j x) (loD h) (hiD h 0 0) := by
      rintro w ⟨v, hv, rfl⟩
      refine ⟨v, ?_, by rw [hz]⟩
      intro i
      have hi := hv i
      simp only [AxialReference.loB, loD, hiD] at hi ⊢
      split_ifs at * <;> omega
    refine ⟨V j, B j, hVB j, ?_, ?_⟩
    · intro μ ν w hw
      have hp := hChart.2.1 j hj 0 x hx μ ν w
        ⟨hSubset hw.1, hSubset hw.2.1, hSubset hw.2.2.1, hSubset hw.2.2.2⟩
      have hdec : ((Lreal[h] ^ 2)⁻¹) ^ (n - j) ≤ 1 := by
        apply pow_le_one₀ (by positivity)
        rw [hL']
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hL)
      exact hp.trans (by nlinarith [mul_le_of_le_one_right hα hdec])
    · intro μ w hw hw'
      have hBm (t : Level[S,j]) (ht : t ∈ D) : Bm z h t := by
        obtain ⟨v, hv, rfl⟩ := ht
        exact bm_ofs hSize' hv
      have hb : BoxBond (img h (base j) j x) h 0 μ w := by
        rw [← hz]
        exact ⟨Or.inl (hBm w hw), Or.inl (hBm _ hw')⟩
      obtain ⟨v, hv, hv₀, hv₁, rfl⟩ := box_site hSize (base j) hx.1 hx.2.1 hx.2.2 hb
      have hEq := hChart.1 j hj.le μ v ⟨hv, hv₀, hv₁⟩
      have hNorm := hChart.2.2.1 j hj.le μ v ⟨hv, hv₀, hv₁⟩
      rw [hL'] at hNorm
      exact ⟨hNorm, hEq.1.symm, hEq.2.symm⟩
  · intro l hl y hy
    obtain ⟨x, hx, _, rfl⟩ := determiningBlock_img S p c hCentre l hl y hy
    obtain ⟨Z, hZ, hZn⟩ := hFactors l hl x hx.1 hx.2.1
    exact ⟨Z, hZ, hZn.trans (mul_le_of_le_one_right (mul_nonneg hC₂ hε)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hL)))⟩

set_option maxHeartbeats 1200000 in
-- Transfer coordinate equality in the extension back to fine block bonds.
/-- Extend the input across one extra block for the relative-average
estimates, preserving the original determining block. -/
theorem exists_move_chart_extension (G : GaugeGroup N) (S : SeqDom) (p : BPt S)
    (U : Cfg[S]) (A : Forms[S]) (c : Fin 4 → ℤ) (hU : IsGField G U)
    (hCentre : baseOf (hS S) S.mT S.k c p.val.1 p.val.1 = crd S p.val.1 p.val.2)
    {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hP : ∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Δy p.val) μ ν x →
      hs ((plaq U μ ν x : Mat) - 1) ≤ β)
    (hA : ∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val →
      A μ x ∈ G.lieC ∧ ‖A μ x‖ ≤ η) :
    ∃ (U' : Cfg[S]) (A' : Forms[S]), IsGField G U' ∧
      AgreesOnDeterminingBlock S p 0 U U' ∧
      AgreesOnDeterminingBlock S p 0 (moveC U A) (moveC U' A') ∧
      (∀ μ x, ‖A' μ x‖ ≤ η) ∧
      let base := baseOf (hS S) S.mT S.k c p.val.1
      ∀ μ ν x, Rg (hS S) p.val.1 0 0 x →
        Rg (hS S) p.val.1 0 0 (x + Pi.single μ 1) →
        Rg (hS S) p.val.1 0 0 (x + Pi.single ν 1) →
        Rg (hS S) p.val.1 0 0 (x + Pi.single μ 1 + Pi.single ν 1) →
        hs ((plaq U' μ ν (img (hS S) (base 0) 0 x) : Mat) - 1) ≤ β := by
  let n := p.val.1
  let h := hS S
  let y := baseOf h S.mT S.k c n 0
  let H := (Hw h n 0).toNat
  let width := Lz h ^ n
  let cube := boxR y (fun _ => -(H : ℤ)) (fun _ => H)
  have hH : (H : ℤ) = Hw h n 0 := Int.toNat_of_nonneg (Hw_nonneg (Nat.zero_le n))
  have hWidth : 1 ≤ width := one_le_pow₀ (Lz_one h)
  have hSize : 2 * (H : ℤ) + width < nn h S.mT S.k 0 := by
    have hSide : 2 * width ≤ (nn h S.mT S.k 0 : ℤ) := calc
      _ ≤ 2 * Lz h ^ (S.mT + S.k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Lz_one h)
          (by have := p.property.1; dsimp only [n]; omega)) (by norm_num)
      _ = _ := by simp [nn, Lz]
    have hTwoH := two_Hw h n 0
    rw [pow_zero, ← hH] at hTwoH
    change 2 * (H : ℤ) = width - 1 at hTwoH
    omega
  have hStep (z : Fin 4 → ℤ) (μ : Fin 4) :
      ofs y (z + Pi.single μ 1) = ofs y z + unit (nn h S.mT S.k 0) μ := by
    rw [ofs_add_single, one_smul]
  have hBlock (x : Level[S,0]) : S.ef x ∈ S.Δy p.val ↔ x ∈ cube := by
    rw [determiningBlock_fine_iff_retainedAverageBlock S p c hCentre x]
    simp only [cube, retainedAverageBlock, hH, y]
    rfl
  have hP₀ (μ ν : Fin 4) (x : Level[S,0]) (hx : PlaqIn cube μ ν x) :
      hs ((plaq U μ ν x : Mat) - 1) ≤ β := by
    by_cases hμν : μ = ν
    · subst ν
      simpa only [plaq_self, Units.val_one, sub_self, hs_zero'] using hβ
    exact hP μ ν x hμν
      ⟨(hBlock _).2 hx.1, (hBlock _).2 hx.2.1, (hBlock _).2 hx.2.2.1, (hBlock _).2 hx.2.2.2⟩
  obtain ⟨U', A', hU', hA', hAgree, hP'⟩ := exists_upperBlockExtension G y 0 H width
    (by omega) hSize U A hU hβ hη hP₀ (fun μ z hz hz' => by
      apply hA μ
      · exact (hBlock _).2 ⟨z, hz, rfl⟩
      · apply (hBlock _).2
        rw [← hStep]
        exact ⟨_, hz', rfl⟩)
  have hRestrict (μ : Fin 4) (x : Level[S,0]) (hx : S.ef x ∈ S.Δy p.val)
      (hx' : S.ef (x + unit _ μ) ∈ S.Δy p.val) : U' μ x = U μ x ∧ A' μ x = A μ x := by
    obtain ⟨z, hz, rfl⟩ := (hBlock x).1 hx
    obtain ⟨z', hz', he⟩ := (hBlock _).1 hx'
    have e : z + Pi.single μ 1 = z' := by
      apply ofs_inj_lt y ((hStep z μ).trans he)
      intro i
      have hlo : -(H : ℤ) ≤ z i := (hz i).1
      have hhi : z i ≤ (H : ℤ) := (hz i).2
      have hlo' : -(H : ℤ) ≤ z' i := (hz' i).1
      have hhi' : z' i ≤ (H : ℤ) := (hz' i).2
      by_cases hi : i = μ
      · subst i
        simp only [Pi.add_apply, Pi.single_eq_same]
        exact abs_lt.mpr (by constructor <;> omega)
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
        exact abs_lt.mpr (by constructor <;> omega)
    exact hAgree μ z hz (e.symm ▸ hz')
  refine ⟨U', A', hU', fun μ x hx hx' => (hRestrict μ x hx hx').1.symm, ?_,
    fun μ x => (hA' μ x).2, ?_⟩
  · intro μ x hx hx'
    have he := hRestrict μ x hx hx'
    simp only [moveC, he.1, he.2]
  · intro base μ ν x hx hxμ hxν hxμν
    have hRg (z) (hz : Rg h n 0 0 z) :
        LatticePaths.InBox (fun _ : Fin 4 => -(H : ℤ))
          (fun i => (H : ℤ) + if i = 0 then width else 0) z := by
      intro i
      simpa only [hH, width, or_self, add_comm (Hw h n 0)] using hz i
    change hs ((plaq U' μ ν (img h y 0 x) : Mat) - 1) ≤ β
    rw [SFBounds.img_zero S]
    exact hP' μ ν x (hRg x hx) (hRg _ hxμ) (hRg _ hxν) (hRg _ hxμν)

set_option maxHeartbeats 1800000 in
-- Assemble the physical scaling, the local chart, and the chain estimate.
/-- The gauged-move estimate of Section 8, on every retained
determining block and at every lattice level supported by that block. -/
theorem retained_gauged_bound [NeZero N]
    (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ C₂ : ℝ, 0 < δ ∧ 0 ≤ C₂ ∧ GaugedMoveBoundAt G h δ C₂ := by
  obtain ⟨c, C₂, hc, hC₂, hChart⟩ := admissibleFactorData_quantitative_chart G hGc h hh
  let L : ℝ := Lreal[h]
  let P := 6 * (h : ℝ) ^ 2 * (Real.sqrt N * 2)
  let T := 2 ^ 9 * L * 2
  let J := 2 ^ 12 * L
  let K := 1 + 131072 * P + 4096 * T + 8 * J + 32 * C₂ + 2 ^ 14
  have hP0 : 0 ≤ P := by dsimp only [P]; positivity
  have hT0 : 0 ≤ T := by dsimp only [T, L]; positivity
  have hJ0 : 0 ≤ J := by dsimp only [J, L]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  let δ := min c (1 / K)
  refine ⟨δ, C₂, lt_min hc (by positivity), hC₂, ?_⟩
  intro S hS_eq p U A α Amax a W D hU hAx hα hαδ hAmax hεδ hPlaquettes hForm n hn x hx
  let ε := a * Amax
  let B : Forms[S] := aC S • A
  have ha : 0 < a := Lattices.sp_pos S.Lpos _
  have hε : 0 ≤ ε := mul_nonneg ha.le hAmax
  have hαChart : α ≤ c := hαδ.trans (min_le_left _ _)
  have hεChart : ε ≤ c := hεδ.trans (min_le_left _ _)
  have hαK : K * α ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).1 (hαδ.trans (min_le_right _ _))
  have hεK : K * ε ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).1 (hεδ.trans (min_le_right _ _))
  have hCast : Lreal[hS S] = (S.L : ℝ) := by exact_mod_cast (L_eq S).symm
  have hL_eq : (S.L : ℝ) = L := by rw [← hCast, hS_eq]
  have hSmallP : 6 * (hS S : ℝ) ^ 2 * (Real.sqrt N * (2 * α)) ≤ 1 / 131072 := by
    have e := mul_le_mul_of_nonneg_right (show 131072 * P ≤ K by
      dsimp only [K]; linarith) hα
    rw [hS_eq]
    dsimp only [P] at e
    nlinarith only [e, hαK]
  have hSmallT : 2 ^ 9 * (S.L : ℝ) * (2 * ε) ≤ 1 / 4096 := by
    have e := mul_le_mul_of_nonneg_right (show 4096 * T ≤ K by dsimp only [K]; linarith) hε
    rw [hL_eq]
    dsimp only [T] at e
    nlinarith only [e, hεK]
  have hSmallLog : 2 ^ 12 * (S.L : ℝ) * ε < Real.log 2 := by
    have e := mul_le_mul_of_nonneg_right (show 8 * J ≤ K by dsimp only [K]; linarith) hε
    rw [hL_eq]
    dsimp only [J] at e
    nlinarith only [e, hεK, log_two_gt_eighth]
  have hSmallF : C₂ * ε ≤ 1 / 32 := by
    have e := mul_le_mul_of_nonneg_right (show 32 * C₂ ≤ K by dsimp only [K]; linarith) hε
    nlinarith only [e, hεK]
  have hSmallProd : 2 ^ 14 * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ 14 ≤ K by dsimp only [K]; linarith) hε).trans hεK
  have hSize (j : ℕ) (hj : j < p.val.1) :
      4 * hS S + 4 ≤ nn (hS S) S.mT S.k j :=
    RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1)
  have hSize' (j : ℕ) (hj : j < p.val.1) :
      4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (hSize j hj)
  obtain ⟨q, hCentre⟩ := exists_determiningChart_centre S p
  let β := α * ((Lreal[hS S] ^ 2)⁻¹) ^ p.val.1
  let η := ε * (Lreal[hS S] ^ p.val.1)⁻¹
  have hRatio : a0 S / a = ((S.L : ℝ) ^ p.val.1)⁻¹ := by
    change a0 S / ((S.L : ℝ) ^ p.val.1 * a0 S) = _
    have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
    field_simp [(a0_pos S).ne']
  have hβ : α * (a0 S / a) ^ 2 = β := by
    rw [hRatio]
    dsimp only [β]
    rw [hCast, ← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm p.val.1 2]
  have hη : a0 S * Amax = η := by
    dsimp only [η, ε]
    rw [hCast, ← hRatio]
    field_simp [ha.ne']
  have hFineForm (μ : Fin 4) (z : Level[S,0]) (hz : S.ef z ∈ S.Δy p.val)
      (hz' : S.ef (z + unit _ μ) ∈ S.Δy p.val) :
      B μ z ∈ G.lieC ∧ ‖B μ z‖ ≤ η := by
    obtain ⟨hLie, hBound⟩ := hForm μ z hz hz'
    refine ⟨?_, ?_⟩
    · obtain ⟨X, hX, Y, hY, he⟩ := hLie
      refine ⟨aC S • X, G.smul_mem_lie hX (a0 S), aC S • Y, G.smul_mem_lie hY (a0 S), ?_⟩
      change aC S • A μ z = (aC S • X) + Complex.I • (aC S • Y)
      rw [he, smul_add, smul_comm (aC S) Complex.I]
    · change ‖aC S • A μ z‖ ≤ η
      rw [norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le, ← hη]
      exact mul_le_mul_of_nonneg_left hBound (a0_pos S).le
  obtain ⟨U', A', hU', hUU', hWW', hA', hP'⟩ := exists_move_chart_extension G S p U B q hU hCentre
    (by dsimp only [β]; positivity) (by dsimp only [η]; positivity)
    (fun μ ν z hne hz => hβ ▸ hPlaquettes μ ν z hne hz) hFineForm
  let W' := moveC U' A'
  have hAx' : AxialOnBlock S p U' := by
    intro j hj y hy
    rw [← transportFromParent_congr_on_determining_block S .mean p hSize' hUU' hj y hy]
    exact hAx j hj y hy
  obtain ⟨hChartLevels, hFactors⟩ := hChart S hS_eq U' hU' p.val.1 p.property.1 0 q α ε hSize
    hα hαChart hε hεChart (fun μ ν z _ => hP' μ ν z) A' (fun μ z _ => hA' μ _)
  obtain ⟨hLocal, hSites⟩ := local_move_chart_of_admissible_levels G hGc S p U' A' q
    hU' hα hε hC₂ hCentre hChartLevels (fun j hj y hLat hRg => by
      obtain ⟨Z, hZ, hZn⟩ := (hFactors j hj y hLat hRg).1
      rw [hCast] at hZn
      exact ⟨Z, hZ, hZn⟩)
  have hData := gaugedMoveChainData_of_local_levels G S p U' W'
    hα hε hSmallP hSmallT hSmallLog hSmallF hAx' hLocal hSites
  have hFine : S.ef (SFCov.ups (hS S) S.mT S.k n x) ∈ S.Δy p.val := by
    change levelPoint S 0 _ ∈ _
    rw [levelPoint_ups S (hn.trans p.property.1)]
    exact hx
  change ‖(admissibleTransformation S .mean U (moveC U B)
    (SFCov.ups (hS S) S.mT S.k n x) : Mat) - 1‖ ≤ _
  rw [admissibleTransformation_congr_on_determining_block S .mean p hSize' hUU' hWW' _ hFine]
  exact retained_gauged_bound_of_chain_data S p U' W' hε hC₂ hSmallProd
    (hSmallF.trans (by norm_num)) hAx' hData hn x hx

end

end CoreLean.RetainedGaugedBound
