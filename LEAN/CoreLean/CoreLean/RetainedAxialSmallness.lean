import CoreLean.RetainedCloseTransports
import CoreLean.RelativeAverageLevels
import CoreLean.StraightExtension
import CoreLean.RetainedLandauGaugeData

/-! Both transport rules in the axial smallness lemma on the retained lattice. -/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedAxialSmallness

open LatticePaths LatticeKappa BlockPaths RelativeAverage RegularAverages AxialReference
  AxialStraightLattice StraightExtension RetainedCloseTransports RetainedGauge

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The centre of the second block of a positive coarse bond. -/
def nextCentre {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (μ : Fin 4) : Site n :=
  ofs y (Pi.single μ ((2 * h + 1 : ℕ) : ℤ))

/-- The union of the endpoint blocks of the coarse bond. -/
def twoBlocks {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (μ : Fin 4) : Set (Site n) :=
  boxR y (loB h) (hiB h μ)

/-- The union `B¹(c)` of the two blocks of a coarse bond is the box `y + [-h, 3h + 1]` in the
direction `μ` and `y + [-h, h]` in the others, the box of `RelativeAverage.quotG_small`. -/
theorem twoBlocks_eq_boxR {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (μ : Fin 4) :
    twoBlocks y h μ = boxR y (loD h) (hiD h μ μ) := by
  unfold twoBlocks loD loB hiD hiB
  simp only [or_self]

/-- The axial smallness lemma with the actual
one-step average and with the constant \(59\sqrt N\) in the manuscript. -/
def AxialSmallnessAt (G : GaugeGroup N) (h : ℕ) (t : TransportRule) (cax : ℝ) : Prop :=
  ∀ {n : ℕ} [NeZero n] (V₀ V : Config N n) (y : Site n) (μ : Fin 4) (α₀ α₁ : ℝ),
    let L : ℝ := (2 * h + 1 : ℕ)
    4 * h + 4 ≤ n → IsGField G V₀ → IsGField G V → 0 ≤ α₀ →
    α₀ + α₁ ≤ cax →
    BlockHolonomies.PlaqBoundHS V₀ (twoBlocks y h μ) (α₀ / L ^ 2) →
    BlockHolonomies.PlaqBoundHS V (twoBlocks y h μ) (α₀ / L ^ 2) →
    (∀ x : Pts h, blockTransport t V y h x = blockTransport t V₀ y h x) →
    (∀ x : Pts h, blockTransport t V (nextCentre y h μ) h x =
      blockTransport t V₀ (nextCentre y h μ) h x) →
    ‖((avgM V y μ h * (avgM V₀ y μ h)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁ →
    ∀ b : Bond n, b.site ∈ twoBlocks y h μ → b.plus ∈ twoBlocks y h μ →
      ‖((V.val b * (V₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤ 59 * Real.sqrt N * α₀ + α₁

/-- The mean transport instance used in the Landau gauge. -/
abbrev MeanAxialSmallnessAt (G : GaugeGroup N) (h : ℕ) (cax : ℝ) : Prop :=
  AxialSmallnessAt G h .mean cax

theorem left_subset {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (μ : Fin 4) :
    block y h ⊆ twoBlocks y h μ := by
  rintro x ⟨v, hv, rfl⟩
  exact ⟨v, inBox_M hv, rfl⟩

theorem right_subset {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (μ : Fin 4) :
    block (nextCentre y h μ) h ⊆ twoBlocks y h μ := by
  rintro x ⟨v, hv, rfl⟩
  refine ⟨(Pi.single μ ((2 * h + 1 : ℕ) : ℤ) : Fin 4 → ℤ) + v,
    inBox_P (inP_shift hv), ?_⟩
  exact ofs_ofs _ _ _

private theorem inM_of_right {h : ℕ} {μ : Fin 4} {v : Fin 4 → ℤ} (hv : InP h μ v) :
    InM h (v - (Pi.single μ ((2 * h + 1 : ℕ) : ℤ) : Fin 4 → ℤ)) := by
  intro σ
  by_cases hσ : σ = μ
  · subst σ
    have hμ := (hv μ).2 rfl
    simp only [Pi.sub_apply, Pi.single_eq_same]
    push_cast
    omega
  · simpa only [Pi.sub_apply, Pi.single_eq_of_ne hσ, sub_zero] using (hv σ).1 hσ

/-- The two-block box is covered by its left and right one-block regions. -/
theorem twoBlocks_endpoints {n : ℕ} [NeZero n] {y x : Site n} {h : ℕ} {μ : Fin 4}
    (hn : 4 * h + 4 ≤ n) (hx : x ∈ twoBlocks y h μ) :
    Bm y h x ∨ Bp y h μ x := by
  obtain ⟨v, hv, rfl⟩ := hx
  have hrep : rep y h (ofs y v) = v := rep_ofs y h fun σ => by
    have hσ := hv σ
    change -(h : ℤ) ≤ v σ ∧ v σ ≤ (if σ = μ then 3 * (h : ℤ) + 1 else h) at hσ
    split_ifs at hσ <;> omega
  unfold Bm Bp
  rw [hrep]
  by_cases hμ : v μ ≤ h
  · left
    intro σ
    have hs := hv σ
    by_cases hσ : σ = μ
    · subst σ
      exact ⟨hs.1, hμ⟩
    · simpa [hiB, loB, hσ] using hs
  · right
    intro σ
    have hs := hv σ
    refine ⟨fun hσ => ?_, fun hσ => ?_⟩
    · simpa [hiB, loB, hσ] using hs
    · subst σ
      have hh : v μ ≤ 3 * (h : ℤ) + 1 := by simpa [hiB] using hs.2
      omega

private def familyOrders (t : TransportRule) (i : Fin P4.length) : List (Fin 4) :=
  match t with
  | .axial => [0, 1, 2, 3]
  | .mean => fullOrd i

private theorem familyOrders_perm (t : TransportRule) (i : Fin P4.length) :
    (familyOrders t i).Perm [0, 1, 2, 3] := by
  cases t
  · exact List.Perm.refl _
  · exact fullOrd_perm i

private theorem familyOrders_base (t : TransportRule) : familyOrders t i0 = [0, 1, 2, 3] := by
  cases t <;> rfl

private theorem family_mean {n : ℕ} [NeZero n] (t : TransportRule)
    (V : Config N n) (y : Site n) (h : ℕ)
    {m : Fin 4 → ℤ} {x : Pts h} (hx : offP h x = m) (hDefined : MeanDefined V y h x) :
    IsMeanOf (fun i => V.hol (stair y m (familyOrders t i) 0))
      i0 (blockTransport t V y h x) := by
  rw [← hx]
  cases t
  · have hPath : holG V y h x (suppOrd h x) = V.hol (stair y (offP h x) [0, 1, 2, 3] 0) := by
      rw [holG, stair_ordG]
      exact congrArg V.hol (stair_filter y (offP h x) [0, 1, 2, 3] 0).symm
    simp only [blockTransport, familyOrders, hPath]
    refine ⟨0, by norm_num, ?_, ?_⟩
    · simp
    · simp [LogM_one]
  · exact (isMeanOf_full_iff_G V y h x _).2 hDefined

/-- The one-block estimate used when both endpoints have the same parent. -/
def AxialOneBlockSmallnessAt (G : GaugeGroup N) (h : ℕ) (t : TransportRule) (cax : ℝ) : Prop :=
  ∀ {n : ℕ} [NeZero n] (V₀ V : Config N n) (z : Site n) (α₀ : ℝ),
    let L : ℝ := (2 * h + 1 : ℕ)
    IsGField G V₀ → IsGField G V → 0 ≤ α₀ → α₀ ≤ cax →
    BlockHolonomies.PlaqBoundHS V₀ (block z h) (α₀ / L ^ 2) →
    BlockHolonomies.PlaqBoundHS V (block z h) (α₀ / L ^ 2) →
    (∀ x : Pts h, blockTransport t V z h x = blockTransport t V₀ z h x) →
    ∀ (m : Fin 4 → ℤ) (ν : Fin 4), InM h m → InM h (m + Pi.single ν 1) →
      ‖((V.val ⟨ofs z m, ν, true⟩ * (V₀.val ⟨ofs z m, ν, true⟩)⁻¹ : GLN) : Mat)
        - 1‖ ≤ 59 * Real.sqrt N * α₀

set_option maxHeartbeats 1200000 in
-- Specialise the lattice one-block estimate to the same canonical path families.
theorem retained_axial_smallness_one_block [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) : ∃ cax : ℝ, 0 < cax ∧ ∀ t, AxialOneBlockSmallnessAt G h t cax := by
  obtain ⟨r₁, hr₁, H₁⟩ := axial_one_block_lattice G hG
  obtain ⟨ρ, hρ, hClose⟩ := retained_close_transports G hG
  let r := min (r₁ / 2) (min (1 / 1536) (ρ / 200))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨r / Real.sqrt N, div_pos hr hsN, ?_⟩
  intro t n _ V₀ V z α₀
  dsimp only
  intro hV₀ hV hα₀ hSmall hP₀ hP hAx m ν hm hm'
  let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  let a := α₀ / L ^ 2
  let β := Real.sqrt N * a
  have ha : 0 ≤ a := by positivity
  have hβ : 0 ≤ β := by positivity
  have haL : a * L ^ 2 = α₀ := div_mul_cancel₀ _ (by positivity)
  have hR : Real.sqrt N * α₀ ≤ r := by
    simpa only [mul_comm] using (le_div_iff₀ hsN).1 hSmall
  have hAux : 6 * (h : ℝ) ^ 2 * β ≤ 3 / 2 * (Real.sqrt N * α₀) :=
    small_aux hsN.le ha haL
  have hβ₁ : 6 * (h : ℝ) ^ 2 * β ≤ r₁ := by
    have hR₁ := hR.trans (min_le_left _ _)
    linarith only [hr₁, hAux, hR₁]
  have hβ512 : 512 * (Real.pi / 2 * (6 * (h : ℝ) ^ 2 * β)) ≤ 1 := by
    have hR₂ := hR.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hπ := mul_le_mul_of_nonneg_right Real.pi_le_four
      (show 0 ≤ 6 * (h : ℝ) ^ 2 * β by positivity)
    linarith only [hAux, hR₂, hπ]
  have hAr : a ≤ ρ / (200 * Real.sqrt N * L ^ 2) := by
    apply (le_div_iff₀ (by positivity)).2
    rw [show a * (200 * Real.sqrt N * L ^ 2) = 200 * (Real.sqrt N * (a * L ^ 2)) by ring, haL]
    have hR₃ := hR.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [hR₃]
  have hOp (W : Config N n) (hW : BlockHolonomies.PlaqBoundHS W (block z h) a) :
      PlaqBound W (block z h) β := by
    intro u v x _ hx
    exact (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left (hW u v x hx) hsN.le)
  have defined (W : Config N n) (hW : IsGField G W)
      (hWP : BlockHolonomies.PlaqBoundHS W (block z h) a) (x : Pts h) :
      MeanDefined W z h x :=
    ((hClose ρ hρ le_rfl) W W z h 0 hh
      (fun b _ _ => ⟨hW.val_mem b, hW.val_mem b⟩)
      (fun u v p hp => (hWP u v p hp).trans hAr)
      (fun b _ _ => by simp) (by positivity) x).1
  obtain ⟨x, hx⟩ := offP_surj h hm
  obtain ⟨x', hx'⟩ := offP_surj h hm'
  obtain ⟨Pre, Post, hSplit⟩ := exists_split ν
  have hMV := family_mean t V z h hx (defined V hV hP x)
  have hMV' := family_mean t V z h hx' (defined V hV hP x')
  rw [hAx x] at hMV
  rw [hAx x'] at hMV'
  have hSize : 0 < P4.length := by rw [P4_length]; norm_num
  have H := H₁ V V₀ hV hV₀ z (loB h) (fun _ => (h : ℤ)) β hβ
    (hOp V hP) (hOp V₀ hP₀) m Pre Post ν
    hSplit (inM_zero h) hm hm' (h : ℝ) (natAbs_le hm) (natAbs_le hm') hβ₁ hβ512
    hSize (familyOrders t) (familyOrders_perm t) i0 (familyOrders_base t)
    (blockTransport t V₀ z h x) (blockTransport t V₀ z h x')
    hMV (family_mean t V₀ z h hx (defined V₀ hV₀ hP₀ x))
    hMV' (family_mean t V₀ z h hx' (defined V₀ hV₀ hP₀ x'))
  have hBound := bound_one hβ (sum_le_three hm (split_length hSplit).2)
  change _ ≤ 59 * L ^ 2 * β at hBound
  refine H.trans (hBound.trans_eq ?_)
  dsimp only [β]
  rw [show 59 * L ^ 2 * (Real.sqrt N * a) = 59 * Real.sqrt N * (a * L ^ 2) by ring, haL]

set_option maxHeartbeats 1000000 in
-- Instantiate the two lattice endpoint estimates with the canonical path families.
theorem retained_axial_smallness [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) : ∃ cax : ℝ, 0 < cax ∧ ∀ t, AxialSmallnessAt G h t cax := by
  obtain ⟨cOne, hcOne, H₁⟩ := retained_axial_smallness_one_block G hG h hh
  obtain ⟨r₂, hr₂, rG, hrG, H₂⟩ := axial_between_lattice
    (ι := Pts h) (P := fun x => Ords (offP h x)) (P' := fun x => Ords (offP h x)) G hG
  obtain ⟨ρ, hρ, hClose⟩ := retained_close_transports G hG
  choose c hc hAvg using fun μ : Fin 4 => avgM_eq_avgB G hG h μ
  let r := min (r₂ / 2)
    (min (1 / 1536) (min (rG / 8) (min (3 / 7) (ρ / 200))))
  have hr : 0 < r :=
    lt_min (by positivity)
      (lt_min (by norm_num) (lt_min (by positivity) (lt_min (by norm_num) (by positivity))))
  let ca := Finset.univ.inf' Finset.univ_nonempty c
  have hca : 0 < ca := (Finset.lt_inf'_iff _).2 fun μ _ => hc μ
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  let cax := min ca (min (r / Real.sqrt N) cOne)
  refine ⟨cax, lt_min hca (lt_min (div_pos hr hsN) hcOne), ?_⟩
  intro t n _ V₀ V y μ α₀ α₁
  dsimp only
  intro hn hV₀ hV hα₀ hSmall hP₀ hP hAx₁ hAx₂ hRel b hb₁ hb₂
  let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  let a := α₀ / L ^ 2
  let β := Real.sqrt N * a
  have hL : 0 < L := by positivity
  have hL₁ : 1 ≤ L := by dsimp [L]; exact_mod_cast (show 1 ≤ 2 * h + 1 by omega)
  have ha : 0 ≤ a := by positivity
  have hβ : 0 ≤ β := by positivity
  have haL : a * L ^ 2 = α₀ := div_mul_cancel₀ _ (by positivity)
  have hα₁ : 0 ≤ α₁ := (norm_nonneg _).trans hRel
  have hα₀cax : α₀ ≤ cax := (le_add_of_nonneg_right hα₁).trans hSmall
  have hα₀ca : α₀ ≤ ca := hα₀cax.trans (min_le_left _ _)
  have hR : Real.sqrt N * α₀ ≤ r := by
    have hle := (le_div_iff₀ hsN).1
      (hα₀cax.trans ((min_le_right _ _).trans (min_le_left _ _)))
    simpa only [mul_comm] using hle
  have hR₂ : Real.sqrt N * α₀ ≤ r₂ / 2 := hR.trans (min_le_left _ _)
  have hR₃ : Real.sqrt N * α₀ ≤ 1 / 1536 :=
    hR.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR₄ : Real.sqrt N * α₀ ≤ rG / 8 :=
    hR.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hR₅ : Real.sqrt N * α₀ ≤ 3 / 7 :=
    hR.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hR₆ : Real.sqrt N * α₀ ≤ ρ / 200 :=
    hR.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hAux : 6 * (h : ℝ) ^ 2 * β ≤ 3 / 2 * (Real.sqrt N * α₀) :=
    small_aux hsN.le ha haL
  have hAux₀ : 0 ≤ 6 * (h : ℝ) ^ 2 * β := by positivity
  have hβ₂ : 6 * (h : ℝ) ^ 2 * β ≤ r₂ := by linarith only [hr₂, hAux, hR₂]
  have hβ512 : 512 * (Real.pi / 2 * (6 * (h : ℝ) ^ 2 * β)) ≤ 1 := by
    have hπ := mul_le_mul_of_nonneg_right Real.pi_le_four hAux₀
    linarith only [hAux, hR₃, hπ]
  have hRa : a ≤ rG / (8 * Real.sqrt N * L ^ 2) := by
    apply (le_div_iff₀ (by positivity)).2
    rw [show a * (8 * Real.sqrt N * L ^ 2) = 8 * (Real.sqrt N * (a * L ^ 2)) by ring, haL]
    linarith only [hR₄]
  have hPi : 7 * Real.sqrt N * L ^ 2 * a ≤ Real.pi := by
    rw [show 7 * Real.sqrt N * L ^ 2 * a = 7 * (Real.sqrt N * (a * L ^ 2)) by ring, haL]
    linarith only [hR₅, Real.pi_gt_three]
  have hAr : a ≤ ρ / (200 * Real.sqrt N * L ^ 2) := by
    apply (le_div_iff₀ (by positivity)).2
    rw [show a * (200 * Real.sqrt N * L ^ 2) = 200 * (Real.sqrt N * (a * L ^ 2)) by ring, haL]
    linarith only [hR₆]
  have hP_op (W : Config N n) (hW : BlockHolonomies.PlaqBoundHS W (twoBlocks y h μ) a) :
      PlaqBound W (twoBlocks y h μ) β := by
    intro u v x _ hx
    exact (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left (hW u v x hx) hsN.le)
  have defined (W : Config N n) (hW : IsGField G W)
      (hWP : BlockHolonomies.PlaqBoundHS W (twoBlocks y h μ) a)
      (z : Site n) (hSub : block z h ⊆ twoBlocks y h μ) (x : Pts h) :
      MeanDefined W z h x :=
    ((hClose ρ hρ le_rfl) W W z h 0 hh
      (fun b _ _ => ⟨hW.val_mem b, hW.val_mem b⟩)
      (fun u v p hPlaq => (hWP u v p ⟨hSub hPlaq.1, hSub hPlaq.2.1,
        hSub hPlaq.2.2.1, hSub hPlaq.2.2.2⟩).trans hAr)
      (fun b _ _ => by simp) (by positivity) x).1
  have hSize : 0 < P4.length := by rw [P4_length]; norm_num
  have hNorm : 59 * L ^ 2 * β = 59 * Real.sqrt N * α₀ := by
    dsimp only [β]
    rw [show 59 * L ^ 2 * (Real.sqrt N * a) = 59 * Real.sqrt N * (a * L ^ 2) by ring, haL]
  have hOne (z : Site n) (hz : block z h ⊆ twoBlocks y h μ)
      (hAx : ∀ x, blockTransport t V z h x = blockTransport t V₀ z h x) (m : Fin 4 → ℤ) (ν : Fin 4)
      (hm : InM h m) (hm' : InM h (m + Pi.single ν 1)) :
      ‖((V.val ⟨ofs z m, ν, true⟩ * (V₀.val ⟨ofs z m, ν, true⟩)⁻¹ : GLN) : Mat)
        - 1‖ ≤ 59 * Real.sqrt N * α₀ + α₁ := by
    have hSmall₁ : α₀ ≤ cOne :=
      hα₀cax.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hMono (W : Config N n) (hW : BlockHolonomies.PlaqBoundHS W (twoBlocks y h μ) a) :
        BlockHolonomies.PlaqBoundHS W (block z h) a :=
      fun κ ρ x hp => hW κ ρ x ⟨hz hp.1, hz hp.2.1, hz hp.2.2.1, hz hp.2.2.2⟩
    exact (H₁ t V₀ V z α₀ hV₀ hV hα₀ hSmall₁ (hMono V₀ hP₀) (hMono V hP)
      hAx m ν hm hm').trans (le_add_of_nonneg_right hα₁)
  have hBetween (m m' : Fin 4 → ℤ) (hm : InM h m) (hm' : InM h m')
      (hs : m' + (Pi.single μ ((2 * h + 1 : ℕ) : ℤ) : Fin 4 → ℤ) = m + Pi.single μ 1) :
      ‖((V.val ⟨ofs y m, μ, true⟩ * (V₀.val ⟨ofs y m, μ, true⟩)⁻¹ : GLN) : Mat)
        - 1‖ ≤ 59 * Real.sqrt N * α₀ + α₁ := by
    obtain ⟨x, hx⟩ := offP_surj h hm
    obtain ⟨x', hx'⟩ := offP_surj h hm'
    obtain ⟨Pre, Post, hSplit⟩ := exists_split μ
    have hLgeom : 4 * L * (h : ℝ) + 6 * (h : ℝ) ^ 2 ≤ 4 * L ^ 2 := by
      dsimp [L]; push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) h]
    have hAvgB (W : Config N n) (hW : IsGField G W)
        (hWP : BlockHolonomies.PlaqBoundHS W (twoBlocks y h μ) a) :
        avgM W y μ h = avgB G W y μ (2 * h + 1) (offP h) (ordG h) := by
      have hAc : a ≤ c μ :=
        (div_le_self hα₀ (one_le_pow₀ hL₁)).trans
          (hα₀ca.trans (Finset.inf'_le _ (Finset.mem_univ μ)))
      apply hAvg μ W hW hn y a ha hAc
      intro u v z hz
      apply hWP u v z
      have hlo : loD h = loB h := rfl
      have hhi : hiD h μ μ = hiB h μ := by
        funext σ
        simp [hiD, hiB]
      simpa only [twoBlocks, hlo, hhi] using hz
    have hz₁ := left_subset y h μ
    have hz₂ := right_subset y h μ
    let y' := nextCentre y h μ
    have hMV := family_mean t V y h hx (defined V hV hP y hz₁ x)
    have hMV' := family_mean t V y' h hx' (defined V hV hP y' hz₂ x')
    rw [hAx₁ x] at hMV
    rw [hAx₂ x'] at hMV'
    have hm1 : InP h μ (m + Pi.single μ 1) := by
      rw [← hs, add_comm]
      exact inP_shift hm'
    have H := H₂ V V₀ hV hV₀ y (loB h) (hiB h μ) μ (2 * h + 1) a (h : ℝ) ha
      (hP_op V hP) (hP_op V₀ hP₀) hRa hPi hLgeom hβ₂ hβ512
      (offP h) (ordG h) (ordG h) (ordG_perm h) (ordG_perm h) (fun p => natAbs_le (offP_inM h p))
      (inBox_M (inM_zero h)) (fun p => inBox_M (offP_inM h p))
      (by simpa only [add_zero] using inBox_P (inP_shift (μ := μ) (inM_zero h)))
      (fun p => inBox_P (inP_shift (offP_inM h p))) m m' Pre Post hSplit hs
      (inBox_M hm) (inBox_P hm1) (inBox_P (inP_update hm')) (inBox_P (inP_shift hm'))
      (natAbs_le hm) (natAbs_le hm') hSize (familyOrders t) (familyOrders_perm t) i0 (familyOrders_base t)
      (blockTransport t V₀ y h x) (blockTransport t V₀ y' h x')
      hMV (family_mean t V₀ y h hx (defined V₀ hV₀ hP₀ y hz₁ x))
      hMV' (family_mean t V₀ y' h hx' (defined V₀ hV₀ hP₀ y' hz₂ x'))
      (avgM V y μ h) (avgM V₀ y μ h) (hAvgB V hV hP) (hAvgB V₀ hV₀ hP₀) α₁ hRel
    have hB := bound_between (N := N) ha (sum_le_three hm' (split_length hSplit).1)
      (sum_le_three hm (split_length hSplit).2)
    change _ ≤ 59 * L ^ 2 * β at hB
    rw [hNorm] at hB
    exact H.trans (by linarith only [hB])
  have posBound (x : Site n) (ν : Fin 4) (hx : x ∈ twoBlocks y h μ)
      (hx' : x + unit n ν ∈ twoBlocks y h μ) :
      ‖((V.val ⟨x, ν, true⟩ * (V₀.val ⟨x, ν, true⟩)⁻¹ : GLN) : Mat) - 1‖ ≤
        59 * Real.sqrt N * α₀ + α₁ := by
    let s : Fin 4 → ℤ := Pi.single μ ((2 * h + 1 : ℕ) : ℤ)
    let m := rep y h x
    let m' := rep y h (x + unit n ν)
    let y' := nextCentre y h μ
    have he : m' = m + Pi.single ν 1 := rep_succ hn (twoBlocks_endpoints hn hx) ν
    have hM : ofs y m = x := ofs_rep y h x
    have hM' : ofs y' (m - s) = x := by
      change ofs (ofs y s) (m - s) = x
      rw [ofs_ofs, show s + (m - s) = m by abel, hM]
    have hCases : InM h m ∨ InP h μ m := twoBlocks_endpoints hn hx
    have hCases' : InM h m' ∨ InP h μ m' := twoBlocks_endpoints hn hx'
    rcases hCases with hm | hm <;> rcases hCases' with hm' | hm'
    · rw [← hM]
      exact hOne y (left_subset y h μ) hAx₁ m ν hm (he ▸ hm')
    · have hdir : ν = μ := by
        by_contra hne
        have ha := hm μ
        have hb := (hm' μ).2 rfl
        have hEq : m' μ = m μ := by
          rw [he, Pi.add_apply, Pi.single_eq_of_ne (fun h : μ = ν => hne h.symm), add_zero]
        omega
      subst ν
      have hmR : InM h (m' - s) := inM_of_right hm'
      have hs : m' - s + s = m + Pi.single μ 1 := by rw [sub_add_cancel, ← he]
      rw [← hM]
      exact hBetween m (m' - s) hm hmR hs
    · exfalso
      have hp := (hm μ).2 rfl
      have hq := hm' μ
      by_cases hμ : μ = ν
      · have hEq : m' μ = m μ + 1 := by
          rw [he, Pi.add_apply, hμ, Pi.single_eq_same]
        omega
      · have hEq : m' μ = m μ := by rw [he, Pi.add_apply, Pi.single_eq_of_ne hμ, add_zero]
        omega
    · have hPlus : (m - s) + Pi.single ν 1 = m' - s := by rw [he]; abel
      rw [← hM']
      exact hOne y' (right_subset y h μ) hAx₂ (m - s) ν (inM_of_right hm)
        (hPlus.symm ▸ inM_of_right hm')
  rcases b with ⟨x, ν, p⟩
  cases p
  · let b : Bond n := ⟨x, ν, false⟩
    have h₁ : b.rev.site ∈ twoBlocks y h μ := hb₂
    have h₂ : b.rev.plus ∈ twoBlocks y h μ := by rw [Bond.rev_plus]; exact hb₁
    have H := posBound b.rev.site ν h₁ h₂
    change ‖((V.val b.rev * (V₀.val b.rev)⁻¹ : GLN) : Mat) - 1‖ ≤ _ at H
    rw [Config.val_rev, Config.val_rev, inv_inv] at H
    let v := V.val b
    let w := V₀.val b
    have hu : IsU v := val_isU hV.gauge b
    have hw : IsU w := val_isU hV₀.gauge b
    have he : v⁻¹ * w = v⁻¹ * ((v * w⁻¹)⁻¹) * (v⁻¹)⁻¹ := by
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    change ‖((v⁻¹ * w : GLN) : Mat) - 1‖ ≤ _ at H
    rw [he, norm_conj_sub_one' hu.inv, norm_inv_sub_one' (hu.mul hw.inv)] at H
    exact H
  · exact posBound x ν hb₁ hb₂

/-- The mean-rule theorem used by the straddling estimate. -/
theorem retained_axial_smallness_mean [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) : ∃ cax : ℝ, 0 < cax ∧ MeanAxialSmallnessAt G h cax := by
  obtain ⟨cax, hcax, H⟩ := retained_axial_smallness G hG h hh
  exact ⟨cax, hcax, H .mean⟩

end CoreLean.RetainedAxialSmallness
