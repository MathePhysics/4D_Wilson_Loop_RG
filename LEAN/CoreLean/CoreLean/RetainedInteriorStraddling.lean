import CoreLean.RetainedAxialSmallness
import CoreLean.RelativeAverageCov
import CoreLean.RetainedAdmissibleIdentity

/-! The estimate for a fine bond crossing from the interior endpoint block to
the exterior endpoint block of a coarse bond. -/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedInteriorStraddling

open LatticePaths LatticeKappa BlockPaths RelativeAverage RegularAverages AxialReference
  RetainedCloseTransports RetainedAxialSmallness

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The straddling estimate after localising the level fields to the two
endpoint blocks. The plaquette, exterior-bond and coarse-bond bounds are
the bounds obtained from regularity and the prescribed layer data. -/
def InteriorStraddlingSideAt (exteriorRight : Bool) (G : GaugeGroup N)
    (h : ℕ) (cax ρG : ℝ) : Prop :=
  ∀ {n : ℕ} [NeZero n] (V₀ V : Config N n) (y : Site n) (μ : Fin 4) (α₀ α₁ : ℝ),
    let L : ℝ := (2 * h + 1 : ℕ)
    let y' := nextCentre y h μ
    let exterior := if exteriorRight then y' else y
    let interior := if exteriorRight then y else y'
    4 * h + 4 ≤ n → IsGField G V₀ → IsGField G V → 0 ≤ α₀ →
    2 * L ^ 2 * α₀ + α₁ ≤ cax →
    2 * α₀ ≤ ρG / (200 * Real.sqrt N * L ^ 2) →
    α₁ ≤ ρG / (24 * Real.pi * L) →
    BlockHolonomies.PlaqBoundHS V₀ (twoBlocks y h μ) (2 * α₀) →
    BlockHolonomies.PlaqBoundHS V (twoBlocks y h μ) (2 * α₀) →
    (∀ x : Pts h, trans V interior h x = trans V₀ interior h x) →
    (∀ b : Bond n, b.site ∈ block exterior h → b.plus ∈ block exterior h →
      ‖((V.val b * (V₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁) →
    ‖((avgM V y μ h * (avgM V₀ y μ h)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁ →
    ∀ b : Bond n, b.site ∈ block y h → b.plus ∈ block y' h →
      ‖((V.val b * (V₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤
        (1 + 48 * Real.pi * L) * α₁ + 2 * L ^ 2 * (59 * Real.sqrt N) * α₀

/-- The straddling estimate with the right endpoint block exterior. -/
abbrev InteriorStraddlingAt (G : GaugeGroup N) (h : ℕ) (cax ρG : ℝ) : Prop :=
  InteriorStraddlingSideAt true G h cax ρG

theorem block_coordinates {n : ℕ} [NeZero n] (y x : Site n) (h : ℕ) :
    x ∈ block y h ↔ ∃ p : Pts h, x = ofs y (offP h p) := by
  constructor
  · rintro ⟨v, hv, hx⟩
    obtain ⟨p, hp⟩ := offP_surj h hv
    exact ⟨p, by rw [hp, ← hx]⟩
  · rintro ⟨p, rfl⟩
    exact ⟨offP h p, offP_inM h p, rfl⟩

private theorem block_offset_injective {n : ℕ} [NeZero n] (y : Site n) (h : ℕ)
    (hn : 4 * h + 4 ≤ n) : Function.Injective fun p : Pts h => ofs y (offP h p) := by
  intro p q hpq
  apply offP_inj h
  exact ofs_inj hn y (fun σ => by have := offP_inM h p σ; omega)
    (fun σ => by have := offP_inM h q σ; omega) hpq

private theorem left_not_right {n : ℕ} [NeZero n] {x y : Site n} {h : ℕ} {μ : Fin 4}
    (hn : 4 * h + 4 ≤ n) (hx : x ∈ block y h) : x ∉ block (nextCentre y h μ) h := by
  rintro ⟨v, hv, hrv⟩
  obtain ⟨w, hw, hlw⟩ := hx
  change InM h v at hv
  change InM h w at hw
  let s : Fin 4 → ℤ := Pi.single μ ((2 * h + 1 : ℕ) : ℤ)
  have hPv : InP h μ (s + v) := inP_shift hv
  have he : ofs y w = ofs y (s + v) := by
    rw [← hlw, hrv]
    exact ofs_ofs y s v
  have hEq := ofs_inj hn y (a := w) (b := s + v)
    (fun σ => by have := hw σ; omega)
    (fun σ => by
      have hh := hPv σ
      by_cases hσ : σ = μ
      · have := hh.2 hσ; omega
      · have := hh.1 hσ; omega) he
  have hμ := congrFun hEq μ
  have hL := (hw μ).2
  have hR := ((hPv μ).2 rfl).1
  omega

private theorem mean_transport_at_centre {n : ℕ} [NeZero n] (V : Config N n) (y : Site n)
    (h : ℕ) (p : Pts h) (hp : offP h p = 0) : trans V y h p = 1 := by
  have hHol (Γ : Ords (offP h p)) : holG V y h p Γ = 1 := by
    unfold holG
    rw [stair_zero_coords y _ _ _ (fun σ _ => by rw [hp]; rfl), hol_nil]
  have hE : expsG V y h p = fun _ => 0 := by
    funext i
    simp [expsG, hHol, LogM_one]
  rw [RelativeAverage.trans, hE, hHol, MeanTransports.mean, meanV_zero (card_ords_pos _)]
  simp

private theorem exponents_small {n : ℕ} [NeZero n] (W : Config N n)
    (hU : W.IsGaugeField) (y : Site n) (h : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hP : PlaqBound W (block y h) β) (hSmall : 6 * (h : ℝ) ^ 2 * β ≤ 1 / 2048)
    (x : Pts h) (i : Fin (nG h x)) : ‖expsG W y h x i‖ ≤ 1 / 1024 := by
  have hPair := paths_pair_bound hU hβ hP _ (inM_zero h) (offP_inM h x)
    (natAbs_le (offP_inM h x)) (ordG h x (enumG h x i)) (ordG h x (firstG h x))
    (ordG_perm h x _) (ordG_perm h x _)
  change ‖(1 / Complex.I : ℂ) •
    LogM ((holG W y h x (enumG h x i) * (holG W y h x (firstG h x))⁻¹ : GLN) : Mat)‖ ≤ _
  rw [norm_smul, Complex.norm_div, norm_one, Complex.norm_I, div_one, one_mul]
  exact (norm_LogM_le ((hPair.trans hSmall).trans (by norm_num))).trans
    (by linarith only [hPair, hSmall])

private theorem correcting_ratio {G : GaugeGroup N} {T₀ T : GLN} {Z : Mat}
    (hT₀ : T₀ ∈ G.carrier) (hZ : Z ∈ G.lie) (hZn : ‖Z‖ ≤ Real.pi)
    (he : T * T₀⁻¹ = expU (Complex.I • Z)) :
    T⁻¹ * T₀ ∈ G.carrier ∧ ‖((T⁻¹ * T₀ : GLN) : Mat) - 1‖ ≤ ‖Z‖ := by
  have hCorrection : T⁻¹ * T₀ = T₀⁻¹ * expU (Complex.I • -Z) * T₀ := by
    rw [MeanTransports.expU_I_neg, ← he]
    simp [_root_.mul_inv_rev]
  have hExpG : expU (Complex.I • -Z) ∈ G.carrier := by
    rw [MeanTransports.expU_I_neg]
    exact G.carrier.inv_mem (by simpa using hZ.2 1)
  have hU : IsU T₀ := G.unitary _ hT₀
  rw [hCorrection]
  refine ⟨G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem hT₀) hExpG) hT₀, ?_⟩
  have hConj : ‖((T₀⁻¹ * expU (Complex.I • -Z) * T₀ : GLN) : Mat) - 1‖ =
      ‖(expU (Complex.I • -Z) : Mat) - 1‖ := by
    simpa only [inv_inv] using
      (norm_conj_sub_one' (h := expU (Complex.I • -Z)) hU.inv)
  rw [hConj, expU_val, ← norm_neg Z]
  have hHermitian : (-Z).IsHermitian := Matrix.IsHermitian.neg hZ.1
  exact (ChartBounds.chart_iii hHermitian (by simpa only [norm_neg] using hZn)).1


set_option maxHeartbeats 950000 in
-- The choice of common radii involves three analytic interfaces on two blocks.
theorem retained_interior_straddling_side [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ cax ρG : ℝ, 0 < cax ∧ 0 < ρG ∧
      ∀ exteriorRight : Bool, InteriorStraddlingSideAt exteriorRight G h cax ρG := by
  classical
  obtain ⟨ρ, hρ, hClose⟩ := retained_close_transports G hG
  obtain ⟨c, hc, hAxSmall⟩ := retained_axial_smallness_mean G hG h hh
  choose cm hcm hMem using fun μ : Fin 4 => trans_mem_G G hG h μ
  let cg := Finset.univ.inf' Finset.univ_nonempty cm
  have hcg : 0 < cg := (Finset.lt_inf'_iff _).2 (fun μ _ => hcm μ)
  let cax := min c cg
  let ρG := min ρ (1 / 4096)
  have hρG : 0 < ρG := lt_min hρ (by norm_num)
  have hρG' : ρG ≤ 1 / 4096 := min_le_right _ _
  refine ⟨cax, ρG, lt_min hc hcg, hρG, ?_⟩
  intro exteriorRight n _ V₀ V y μ α₀ α₁
  dsimp only
  intro hn hV₀ hV hα₀ hSmall hPlaq hα₁bound hP₀ hP hAx hBond hAvg b hb₁ hb₂
  let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  let y' := nextCentre y h μ
  let exterior := if exteriorRight then y' else y
  let interior := if exteriorRight then y else y'
  let B := twoBlocks y h μ
  have hL : 0 < L := by positivity
  have hL₁ : 1 ≤ L := by dsimp [L]; exact_mod_cast (show 1 ≤ 2 * h + 1 by omega)
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hα₁ : 0 ≤ α₁ := (norm_nonneg _).trans hAvg
  have hAsc : 2 * L ^ 2 * α₀ + α₁ ≤ c := hSmall.trans (min_le_left _ _)
  have hαL : 2 * α₀ ≤ 2 * L ^ 2 * α₀ := by
    have he : (2 : ℝ) ≤ 2 * L ^ 2 := by nlinarith only [hL₁]
    exact mul_le_mul_of_nonneg_right he hα₀
  have hMemα : 2 * α₀ ≤ cm μ := by
    exact hαL.trans ((le_add_of_nonneg_right hα₁).trans
      (hSmall.trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ μ)))))
  have hRight : block y' h ⊆ B := right_subset y h μ
  have hLeft : block y h ⊆ B := left_subset y h μ
  have hExt : block exterior h ⊆ B := by
    cases exteriorRight
    · exact hLeft
    · exact hRight
  have hInt : block interior h ⊆ B := by
    cases exteriorRight
    · exact hRight
    · exact hLeft
  have hDisjoint {z : Site n} (hz : z ∈ block interior h) : z ∉ block exterior h := by
    cases exteriorRight
    · intro hz'
      exact left_not_right hn (by simpa [exterior] using hz') (by simpa [interior] using hz)
    · exact left_not_right hn (by simpa [interior] using hz)
  have hLocalP : BlockHolonomies.PlaqBoundHS V₀ (block exterior h)
      (ρG / (200 * Real.sqrt N * L ^ 2)) := by
    intro u v z hz
    exact (hP₀ u v z ⟨hExt hz.1, hExt hz.2.1, hExt hz.2.2.1, hExt hz.2.2.2⟩).trans hPlaq
  have hExteriorEq : exterior = ofs y (endW h μ exteriorRight) := by
    cases exteriorRight <;> simp [exterior, y', endW, nextCentre, ofs_zero]
  have hMemExt (p : Pts h) : trans V₀ exterior h p ∈ G.carrier := by
    rw [hExteriorEq]
    apply hMem μ V₀ hV₀ hn y (2 * α₀) (by positivity) hMemα _ exteriorRight p
    intro u v z hz
    have hlo : loD h = loB h := rfl
    have hhi : hiD h μ μ = hiB h μ := by funext σ; simp [hiD, hiB]
    exact hP₀ u v z (by simpa only [twoBlocks, hlo, hhi] using hz)
  have hExp (p : Pts h) : ∃ Z ∈ G.lie,
      trans V exterior h p * (trans V₀ exterior h p)⁻¹ = expU (Complex.I • Z) ∧
      ‖Z‖ ≤ 48 * Real.pi * L * α₁ :=
    ((hClose ρG hρG (min_le_left _ _)) V₀ V exterior h α₁ hh
      (fun t _ _ => ⟨hV₀.val_mem t, hV.val_mem t⟩)
      hLocalP hBond hα₁bound p).2.2
  have hZπ : 48 * Real.pi * L * α₁ ≤ Real.pi := by
    have hα := (le_div_iff₀ (by positivity : 0 < 24 * Real.pi * L)).1 hα₁bound
    have he : 48 * Real.pi * L * α₁ = 2 * (α₁ * (24 * Real.pi * L)) := by ring
    rw [he]
    linarith only [hα, hρG', Real.pi_gt_three]
  let f := fun p : Pts h => ofs exterior (offP h p)
  let F := fun p => (trans V exterior h p)⁻¹ * trans V₀ exterior h p
  have hF (p : Pts h) : F p ∈ G.carrier ∧ ‖(F p : Mat) - 1‖ ≤ 48 * Real.pi * L * α₁ := by
    obtain ⟨Z, hZ, he, hZn⟩ := hExp p
    have H := correcting_ratio (hMemExt p) hZ (hZn.trans hZπ) he
    exact ⟨H.1, H.2.trans hZn⟩
  let g := fun z : Site n => if z ∈ block exterior h then F (Function.invFun f z) else 1
  have hgAt (p : Pts h) : g (f p) = F p := by
    have hm := (block_coordinates exterior (f p) h).2 ⟨p, rfl⟩
    simp only [g, ite_eq_left hm]
    rw [Function.leftInverse_invFun (block_offset_injective exterior h hn) p]
  have hgG (z : Site n) : g z ∈ G.carrier := by
    dsimp only [g]
    split_ifs with hz
    · exact (hF _).1
    · exact G.carrier.one_mem
  have hgInt (z : Site n) (hz : z ∈ block interior h) : g z = 1 :=
    ite_eq_right (hDisjoint hz)
  have hgInterior : g interior = 1 := hgInt interior ⟨0, inM_zero h, (ofs_zero interior).symm⟩
  obtain ⟨p₀, hp₀⟩ := offP_surj h (inM_zero h)
  have hf₀ : f p₀ = exterior := by dsimp only [f]; rw [hp₀, ofs_zero]
  have hgExterior : g exterior = 1 := by
    rw [← hf₀, hgAt]
    simp [F, mean_transport_at_centre V exterior h p₀ hp₀,
      mean_transport_at_centre V₀ exterior h p₀ hp₀]
  have hgY : g y = 1 := by
    cases exteriorRight
    · exact hgExterior
    · exact hgInterior
  have hgY' : g y' = 1 := by
    cases exteriorRight
    · exact hgInterior
    · exact hgExterior
  let β := Real.sqrt N * (2 * α₀)
  have hβ : 0 ≤ β := by positivity
  have hβL : β * L ^ 2 ≤ ρG / 200 := by
    have HH := (le_div_iff₀ (by positivity : 0 < 200 * Real.sqrt N * L ^ 2)).1 hPlaq
    have e : 2 * α₀ * (200 * Real.sqrt N * L ^ 2) = 200 * (β * L ^ 2) := by
      dsimp only [β]; ring
    rw [e] at HH
    linarith only [HH]
  have hβSmall : 6 * (h : ℝ) ^ 2 * β ≤ 1 / 2048 := by
    have bound := AxialStraightLattice.small_aux (h := h) hsN.le
      (show 0 ≤ 2 * α₀ by positivity) (show (2 * α₀) * L ^ 2 = 2 * α₀ * L ^ 2 from rfl)
    have e : Real.sqrt N * (2 * α₀ * L ^ 2) = β * L ^ 2 := by dsimp only [β]; ring
    rw [e] at bound
    change 6 * (h : ℝ) ^ 2 * β ≤ _ at bound
    linarith only [bound, hβL, hρG']
  have hOp : PlaqBound V₀ B β := by
    intro κ τ z _ hz
    exact (opNorm_le_sqrt_mul_hs _).trans
      (mul_le_mul_of_nonneg_left (hP₀ κ τ z hz) hsN.le)
  have hAd (z : Site n) (hz : g z = 1) (X : Mat) : ‖Ad (g z) X‖ ≤ 2 * ‖X‖ := by
    have he : Ad (g z) X = X := by rw [hz]; simp [Ad]
    rw [he]
    linarith only [norm_nonneg X]
  have hGaugeInt (p : Pts h) :
      trans V interior h p = trans (V₀.gauge g) interior h p := by
    rw [trans_gauge V₀ g interior h p (hAd interior hgInterior)
      (exponents_small V₀ hV₀.gauge interior h hβ (plaqBound_mono hInt hOp) hβSmall p), hgInterior,
      hgInt _ ((block_coordinates interior (ofs interior (offP h p)) h).2 ⟨p, rfl⟩)]
    simpa using hAx p
  have hGaugeExt (p : Pts h) :
      trans V exterior h p = trans (V₀.gauge g) exterior h p := by
    rw [trans_gauge V₀ g exterior h p (hAd exterior hgExterior)
      (exponents_small V₀ hV₀.gauge exterior h hβ (plaqBound_mono hExt hOp) hβSmall p)]
    change trans V exterior h p = g exterior * trans V₀ exterior h p * (g (f p))⁻¹
    rw [hgExterior, hgAt]
    simp only [F, one_mul, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]
  have hGaugeLeft : ∀ p : Pts h, trans V y h p = trans (V₀.gauge g) y h p := by
    cases exteriorRight
    · exact hGaugeExt
    · exact hGaugeInt
  have hGaugeRight : ∀ p : Pts h, trans V y' h p = trans (V₀.gauge g) y' h p := by
    cases exteriorRight
    · exact hGaugeInt
    · exact hGaugeExt
  have hgV : IsGField G (V₀.gauge g) := by
    intro ν z
    exact G.carrier.mul_mem (G.carrier.mul_mem (hgG z) (hV₀ ν z))
      (G.carrier.inv_mem (hgG (z + unit n ν)))
  have hgP : BlockHolonomies.PlaqBoundHS (V₀.gauge g) B (2 * α₀) := by
    intro ν κ z hz
    rw [plaq_gauge]
    have hu : IsU (g z) := G.unitary _ (hgG z)
    have e : hs (((g z * plaq V₀ ν κ z * (g z)⁻¹ : GLN) : Mat) - 1) =
        hs (((plaq V₀ ν κ z : GLN) : Mat) - 1) := by
      simpa only [inv_inv] using (BlockHolonomies.hs_conj_sub_one (V := plaq V₀ ν κ z) hu.inv)
    rw [e]
    exact hP₀ ν κ z hz
  have hgAvg : ‖((avgM V y μ h * (avgM (V₀.gauge g) y μ h)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁ := by
    rw [avgM_gauge, hgY, show cPlus y μ h = y' from rfl, hgY']
    simpa only [_root_.inv_one, one_mul, mul_one] using hAvg
  have eα : (2 * L ^ 2 * α₀) / L ^ 2 = 2 * α₀ := by
    field_simp [ne_of_gt hL]
  have H := hAxSmall (V₀.gauge g) V y μ (2 * L ^ 2 * α₀) α₁ hn hgV hV (by positivity)
    hAsc (by rw [eα]; exact hgP) (by rw [eα]; exact hP)
    hGaugeLeft hGaugeRight hgAvg b (hLeft hb₁) (hRight hb₂)
  have hgNearExt (z : Site n) (hz : z ∈ block exterior h) :
      ‖(g z : Mat) - 1‖ ≤ 48 * Real.pi * L * α₁ := by
    obtain ⟨p, hp⟩ := (block_coordinates exterior z h).1 hz
    change z = f p at hp
    rw [hp, hgAt]
    exact (hF p).2
  have hgNear : ‖(g b.site : Mat) - 1‖ + ‖(g b.plus : Mat) - 1‖ ≤ 48 * Real.pi * L * α₁ := by
    cases exteriorRight
    · rw [hgInt b.plus hb₂, Units.val_one, sub_self, norm_zero, add_zero]
      exact hgNearExt b.site hb₁
    · rw [hgInt b.site hb₁, Units.val_one, sub_self, norm_zero, zero_add]
      exact hgNearExt b.plus hb₂
  let W := V.val b * ((V₀.gauge g).val b)⁻¹
  have hW : IsU W := (val_isU hV.gauge _).mul (val_isU hgV.gauge _).inv
  have hFac : V.val b * (V₀.val b)⁻¹ =
      W * (g b.site * (V₀.val b * (g b.plus)⁻¹ * (V₀.val b)⁻¹)) := by
    dsimp only [W]
    rw [Config.val_gauge]
    group
  rw [hFac]
  refine (norm_mul_sub_one_le hW).trans ?_
  have hEnd := norm_mul_sub_one_le
    (h := V₀.val b * (g b.plus)⁻¹ * (V₀.val b)⁻¹) (G.unitary _ (hgG b.site))
  rw [norm_conj_sub_one' (val_isU hV₀.gauge b), norm_inv_sub_one' (G.unitary _ (hgG b.plus))] at hEnd
  have hSum := add_le_add H hgNear
  exact (add_le_add le_rfl hEnd).trans (by linarith only [hSum])

theorem retained_interior_straddling [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ cax ρG : ℝ, 0 < cax ∧ 0 < ρG ∧ InteriorStraddlingAt G h cax ρG := by
  obtain ⟨cax, ρG, hc, hρ, hBoth⟩ := retained_interior_straddling_side G hG h hh
  exact ⟨cax, ρG, hc, hρ, hBoth true⟩

/-- Gauge-group membership on the bonds with both ends in the given region. -/
def LocalGaugeField {n : ℕ} [NeZero n] (G : GaugeGroup N) (B : Set (Site n))
    (V : Config N n) : Prop :=
  ∀ b : Bond n, b.site ∈ B → b.plus ∈ B → V.val b ∈ G.carrier

theorem straddling_in_local_fields {n : ℕ} [NeZero n] {G : GaugeGroup N}
    {h : ℕ} {cax ρG : ℝ} (exteriorRight : Bool)
    (hLocal : InteriorStraddlingSideAt exteriorRight G h cax ρG)
    (V₀ V : Config N n) (y : Site n) (μ : Fin 4) (α₀ α₁ : ℝ) :
    let L : ℝ := (2 * h + 1 : ℕ)
    let y' := nextCentre y h μ
    let exterior := if exteriorRight then y' else y
    let interior := if exteriorRight then y else y'
    let B := twoBlocks y h μ
    4 * h + 4 ≤ n → LocalGaugeField G B V₀ → LocalGaugeField G B V → 0 ≤ α₀ →
    2 * L ^ 2 * α₀ + α₁ ≤ cax →
    2 * α₀ ≤ ρG / (200 * Real.sqrt N * L ^ 2) →
    α₁ ≤ ρG / (24 * Real.pi * L) →
    BlockHolonomies.PlaqBoundHS V₀ B (2 * α₀) →
    BlockHolonomies.PlaqBoundHS V B (2 * α₀) →
    (∀ x : Pts h, trans V interior h x = trans V₀ interior h x) →
    (∀ b : Bond n, b.site ∈ block exterior h → b.plus ∈ block exterior h →
      ‖((V.val b * (V₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁) →
    ‖((avgM V y μ h * (avgM V₀ y μ h)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁ →
    ∀ b : Bond n, b.site ∈ block y h → b.plus ∈ block y' h →
      ‖((V.val b * (V₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤
        (1 + 48 * Real.pi * L) * α₁ + 2 * L ^ 2 * (59 * Real.sqrt N) * α₀ := by
  intro L y' exterior interior B hn hV₀ hV hα₀ hSmall hPlaq hα₁bound hP₀ hP hAx hBond hAvg b hb₁ hb₂
  have hLeft : block y h ⊆ B := left_subset y h μ
  have hRight : block y' h ⊆ B := right_subset y h μ
  have hExt : block exterior h ⊆ B := by
    cases exteriorRight
    · exact hLeft
    · exact hRight
  have hInt : block interior h ⊆ B := by
    cases exteriorRight
    · exact hRight
    · exact hLeft
  have hBox (x : Site n) (hx : Bm y h x ∨ Bp y h μ x) : x ∈ B := by
    refine ⟨rep y h x, ?_, (StraightExtension.ofs_rep y h x).symm⟩
    exact hx.elim inBox_M inBox_P
  have hM (W : Config N n) : avgM (extend B W) y μ h = avgM W y μ h := by
    apply avgM_local (by omega : 4 * h + 2 ≤ n)
    intro ν x hx hx'
    exact extend_val W ⟨x, ν, true⟩ (hBox x hx) (hBox _ hx')
  have hCurv (W : Config N n) (hW : BlockHolonomies.PlaqBoundHS W B (2 * α₀)) :
      BlockHolonomies.PlaqBoundHS (extend B W) B (2 * α₀) := by
    intro ν κ x hx
    rw [extend_plaq W hx]
    exact hW ν κ x hx
  have H := hLocal (extend B V₀) (extend B V) y μ α₀ α₁ hn
    (extend_isGField hV₀) (extend_isGField hV) hα₀ hSmall hPlaq hα₁bound
    (hCurv V₀ hP₀) (hCurv V hP) (fun x => by
      rw [extend_trans_of_subset V interior h x hInt, extend_trans_of_subset V₀ interior h x hInt]
      exact hAx x)
    (fun t ht ht' => by
      rw [extend_val V t (hExt ht) (hExt ht'), extend_val V₀ t (hExt ht) (hExt ht')]
      exact hBond t ht ht')
    (by rw [hM V, hM V₀]; exact hAvg) b hb₁ hb₂
  rw [extend_val V b (hLeft hb₁) (hRight hb₂), extend_val V₀ b (hLeft hb₁) (hRight hb₂)] at H
  exact H

section Sequence

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge

local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

theorem levelPoint_step (S : SeqDom) {j : ℕ} (hj : j ≤ S.k)
    (x : Level[S,j]) (ν : Fin 4) :
    levelPoint S j (x + unit _ ν) = levelPoint S j x + SequenceIndex.step S j ν := by
  have he : ofs x (Pi.single ν 1) = x + unit _ ν := by
    simpa only [zero_add, ofs_zero] using ofs1 x 0 ν
  rw [← he, levelPoint_ofs S hj]
  congr 1
  funext σ
  by_cases hσ : σ = ν <;> simp [SequenceIndex.step, hσ]

theorem levelCoordinates (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (x : Level[S,j]) :
    crd S j (levelPoint S j x) = x := by
  have hi : Function.Injective (levelPoint S j) := by
    apply Lattices.emb_injective S.Lpos
    simp [nn, ← L_eq]
  exact hi (levelPoint_crd S hj (levelPoint_mem_lattice S hj x))

theorem axis_at_interior_parent (S : SeqDom) (U₀ U : Cfg[S])
    (hAx : InAxialGauge S .mean U₀ U) {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1])
    (hy : levelPoint S (j + 1) y ∈ S.Ω (j + 1)) :
    ∀ p : Pts (hS S),
      trans (averaged S U j) (up (hS S) S.mT S.k j y) (hS S) p =
        trans (averaged S U₀ j) (up (hS S) S.mT S.k j y) (hS S) p := by
  let z := levelPoint S (j + 1) y
  have hFine := SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S (Nat.succ_le_of_lt hj) y)
  obtain ⟨⟨l, x⟩, ⟨hx, hCell⟩, _⟩ := S.blocks_partition_fine hFine
  have hq : z ∈ (S.Ω l \ S.Ω (l + 1)) ∩ S.TL 0 := by
    rw [S.layer_fine hx.1]
    exact Set.mem_iUnion₂.2 ⟨x, hx.2, hCell⟩
  have hlt : j < l := by
    by_contra! hle
    exact hq.1.2 (S.Ω_anti (Nat.succ_le_succ hle) hy)
  exact hAx ⟨(l, x), hx⟩ j hlt y hCell

theorem exterior_child (S : SeqDom) {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1])
    (hy : levelPoint S (j + 1) y ∉ S.Ω (j + 1)) (p : Pts (hS S)) :
    levelPoint S j (ofs (up (hS S) S.mT S.k j y) (offP (hS S) p)) ∉ S.Ω (j + 1) := by
  let x := levelPoint S j (ofs (up (hS S) S.mT S.k j y) (offP (hS S) p))
  intro hx
  have hx' := hx
  rw [S.Ω_eq_cells (Nat.succ_le_of_lt hj)] at hx'
  obtain ⟨z, ⟨hzT, hzΩ⟩, hz⟩ := Set.mem_iUnion₂.1 hx'
  have hCell := child_mem_parent_cell S hj y (offP (hS S) p) (offP_inM _ p)
  have hLat := levelPoint_mem_lattice S (Nat.succ_le_of_lt hj) y
  have hFine := SFBounds.T_zero_of_mem S
    (levelPoint_mem_lattice S (Nat.le_of_lt hj) (ofs (up (hS S) S.mT S.k j y) (offP (hS S) p)))
  obtain ⟨z₀, _, hUnique⟩ := S.unique_cell (Nat.succ_le_of_lt hj) hFine
  have h1 := hUnique z ⟨hzT, hz⟩
  have h2 := hUnique (levelPoint S (j + 1) y) ⟨hLat, hCell⟩
  exact hy ((h1.trans h2.symm) ▸ hzΩ)

private theorem layer_parent_and_exterior (S : SeqDom) (exteriorRight : Bool)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {j : ℕ} (hj : j < S.k)
    (y : Level[S,j + 1]) (μ : Fin 4) :
    let exterior := if exteriorRight then y + unit _ μ else y
    let interior := if exteriorRight then y else y + unit _ μ
    levelPoint S (j + 1) interior ∈ S.Ω (j + 1) →
    levelPoint S (j + 1) exterior ∉ S.Ω (j + 1) →
    SequenceIndex.IsLayerBond S (j + 1, levelPoint S (j + 1) y, μ) ∧
      ∀ x : Level[S,j], x ∈ block (up (hS S) S.mT S.k j exterior) (hS S) →
        levelPoint S j x ∈ S.Ω j \ S.Ω (j + 1) := by
  intro exterior interior hIn hOut
  let z := levelPoint S (j + 1) y
  let z' := levelPoint S (j + 1) (y + unit _ μ)
  let zExt := levelPoint S (j + 1) exterior
  let zInt := levelPoint S (j + 1) interior
  have hStep : z' = z + SequenceIndex.step S (j + 1) μ :=
    levelPoint_step S (Nat.succ_le_of_lt hj) y μ
  have hBend : z' = S.bend (j + 1) z μ := by
    rw [hStep, SeqDom.bend]
    congr 1
    funext ν
    simp [SequenceIndex.step, Pi.single_apply]
  have hDist : dist z' z ≤ sp S.L S.k (j + 1) := by
    rw [dist_comm, hBend]
    exact S.dist_bend (j + 1) z μ
  have hDistSide : dist zExt zInt ≤ sp S.L S.k (j + 1) := by
    cases exteriorRight
    · change dist z z' ≤ _
      rwa [dist_comm]
    · exact hDist
  have hzIntOut : zInt ∉ S.Ω (j + 2) := by
    intro hz
    by_cases hj' : j + 2 ≤ S.k
    · have hD := hDistSide.trans (S.sp_mono (show j + 1 ≤ j + 2 by omega))
      have hD' : dist zExt zInt ≤ 3 / 2 * sp S.L S.k (j + 2) := by
        linarith only [hD, (Lattices.sp_pos (k := S.k) S.Lpos (j + 2)).le]
      exact hOut (S.layer_bonds_i_two hRM hj' hz hD')
    · rw [S.Ω_top (j + 2) (by omega)] at hz
      exact hz
  have hzExtOut : zExt ∉ S.Ω (j + 2) :=
    fun hz => hOut (S.Ω_succ (j + 1) hz)
  constructor
  · change j + 1 ≤ S.k ∧ z ∈ S.TL (j + 1) ∧
      (z ∈ S.Ω (j + 1) ∨ z + SequenceIndex.step S (j + 1) μ ∈ S.Ω (j + 1)) ∧
      z ∉ S.Ω (j + 2) ∧ z + SequenceIndex.step S (j + 1) μ ∉ S.Ω (j + 2)
    rw [← hStep]
    refine ⟨Nat.succ_le_of_lt hj, levelPoint_mem_lattice S (Nat.succ_le_of_lt hj) y, ?_⟩
    cases exteriorRight
    · exact ⟨Or.inr hIn, hzExtOut, hzIntOut⟩
    · exact ⟨Or.inl hIn, hzIntOut, hzExtOut⟩
  · intro x hx
    obtain ⟨p, rfl⟩ := (block_coordinates _ _ _).1 hx
    have hCell := child_mem_parent_cell S hj exterior (offP (hS S) p)
      (offP_inM _ p)
    have hCellDist : dist (levelPoint S j (ofs (up (hS S) S.mT S.k j exterior)
        (offP (hS S) p))) zExt ≤ sp S.L S.k (j + 1) / 2 := by
      simpa only [Δ, mem_cell, dist_eq_norm] using hCell
    have hToInside := (dist_triangle _ zExt zInt).trans (add_le_add hCellDist hDistSide)
    have hToInside' : dist (levelPoint S j (ofs (up (hS S) S.mT S.k j exterior)
        (offP (hS S) p))) zInt ≤ 3 / 2 * sp S.L S.k (j + 1) := by
      linarith only [hToInside]
    exact ⟨S.layer_bonds_i_two hRM (Nat.succ_le_of_lt hj) hIn hToInside',
      exterior_child S hj exterior hOut p⟩

theorem ratio_on_layer (S : SeqDom) (U₀ U : Cfg[S]) {α₁ : ℝ}
    (hData : ∀ c : LBond S,
      ‖((layerData S U c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁)
    {j : ℕ} (hj : j ≤ S.k) (x : Level[S,j]) (ν : Fin 4)
    (hb : SequenceIndex.IsLayerBond S (j, levelPoint S j x, ν)) :
    ‖((averaged S U j ν x * (averaged S U₀ j ν x)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁ := by
  let c : LBond S := ⟨(j, levelPoint S j x, ν), hb⟩
  have h := hData c
  change ‖((averaged S U j ν (crd S j (levelPoint S j x)) *
    (averaged S U₀ j ν (crd S j (levelPoint S j x)))⁻¹ : GLN) : Mat) - 1‖ ≤ α₁ at h
  rwa [levelCoordinates S hj x] at h

set_option maxHeartbeats 650000 in
-- Translate the four level-coordinate hypotheses back to the sequence indices.
/-- The straddling bound on the actual averaged configurations of a sequence.
The two plaquette hypotheses are the level bounds given by regular averaging. -/
theorem retained_interior_straddling_of_level_plaquettes_side [NeZero N] {G : GaugeGroup N}
    (exteriorRight : Bool) (S : SeqDom) (U₀ U : Cfg[S]) {cax ρG α₀ α₁ : ℝ}
    (hLocal : InteriorStraddlingSideAt exteriorRight G (hS S) cax ρG)
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) (hAx : InAxialGauge S .mean U₀ U)
    (hData : ∀ c : LBond S,
      ‖((layerData S U c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁)
    {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1]) (μ : Fin 4)
    (hIn : levelPoint S (j + 1) (if exteriorRight then y else y + unit _ μ) ∈ S.Ω (j + 1))
    (hOut : levelPoint S (j + 1) (if exteriorRight then y + unit _ μ else y) ∉ S.Ω (j + 1)) :
    let z := up (hS S) S.mT S.k j y
    let B := twoBlocks z (hS S) μ
    let V₀ := averaged S U₀ j
    let V := averaged S U j
    LocalGaugeField G B V₀ → LocalGaugeField G B V → 0 ≤ α₀ →
    2 * (S.L : ℝ) ^ 2 * α₀ + α₁ ≤ cax →
    2 * α₀ ≤ ρG / (200 * Real.sqrt N * (S.L : ℝ) ^ 2) →
    α₁ ≤ ρG / (24 * Real.pi * (S.L : ℝ)) →
    BlockHolonomies.PlaqBoundHS V₀ B (2 * α₀) →
    BlockHolonomies.PlaqBoundHS V B (2 * α₀) →
    ∀ b : Bond (nn (hS S) S.mT S.k j),
      b.site ∈ block z (hS S) → b.plus ∈ block (nextCentre z (hS S) μ) (hS S) →
      ‖((V.val b * (V₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤
        (1 + 48 * Real.pi * (S.L : ℝ)) * α₁ + 2 * (S.L : ℝ) ^ 2 * (59 * Real.sqrt N) * α₀ := by
  intro z B V₀ V hV₀ hV hα₀ hSmall hPlaq hα₁bound hP₀ hP b hb₁ hb₂
  let z' := up (hS S) S.mT S.k j (y + unit _ μ)
  let interior := if exteriorRight then y else y + unit _ μ
  let exterior := if exteriorRight then y + unit _ μ else y
  let zExt := up (hS S) S.mT S.k j exterior
  have he : nextCentre z (hS S) μ = z' := SFCov.ofs_up_single _ _ _ _ hj y μ
  have heExt : (if exteriorRight then nextCentre z (hS S) μ else z) = zExt := by
    cases exteriorRight
    · rfl
    · exact he
  have heInt : (if exteriorRight then z else nextCentre z (hS S) μ) =
      up (hS S) S.mT S.k j interior := by
    cases exteriorRight
    · exact he
    · rfl
  have hExtB : block zExt (hS S) ⊆ B := by
    rw [← heExt]
    cases exteriorRight
    · exact left_subset z (hS S) μ
    · exact right_subset z (hS S) μ
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  obtain ⟨hParent, hExterior⟩ := layer_parent_and_exterior S exteriorRight hRM₂ hj y μ hIn hOut
  have hExteriorRatio :
      ∀ t : Bond (nn (hS S) S.mT S.k j), t.site ∈ block zExt (hS S) →
        t.plus ∈ block zExt (hS S) → ‖((V.val t * (V₀.val t)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁ := by
    have hPositive (x : Level[S,j]) (ν : Fin 4) (hx : x ∈ block zExt (hS S))
        (hx' : x + unit _ ν ∈ block zExt (hS S)) :
        ‖((V.val ⟨x, ν, true⟩ * (V₀.val ⟨x, ν, true⟩)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁ := by
      have h₁ := hExterior x hx
      have h₂ := hExterior (x + unit _ ν) hx'
      have ht : SequenceIndex.IsLayerBond S (j, levelPoint S j x, ν) := by
        change j ≤ S.k ∧ levelPoint S j x ∈ S.TL j ∧
          (levelPoint S j x ∈ S.Ω j ∨ levelPoint S j x + SequenceIndex.step S j ν ∈ S.Ω j) ∧
          levelPoint S j x ∉ S.Ω (j + 1) ∧
          levelPoint S j x + SequenceIndex.step S j ν ∉ S.Ω (j + 1)
        rw [← levelPoint_step S hj.le x ν]
        exact ⟨hj.le, levelPoint_mem_lattice S hj.le x, Or.inl h₁.1, h₁.2, h₂.2⟩
      exact ratio_on_layer S U₀ U hData hj.le x ν ht
    rintro ⟨x, ν, p⟩ hx hx'
    cases p
    · let t : Bond (nn (hS S) S.mT S.k j) := ⟨x, ν, false⟩
      have ht : t.rev.plus ∈ block zExt (hS S) := by rw [Bond.rev_plus]; exact hx
      have H := hPositive t.rev.site ν hx' ht
      change ‖((V.val t.rev * (V₀.val t.rev)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁ at H
      rw [Config.val_rev, Config.val_rev, inv_inv] at H
      let v := V.val t
      let w := V₀.val t
      have hu : IsU v := G.unitary _ (hV t (hExtB hx) (hExtB hx'))
      have hw : IsU w := G.unitary _ (hV₀ t (hExtB hx) (hExtB hx'))
      have e : v⁻¹ * w = v⁻¹ * ((v * w⁻¹)⁻¹) * (v⁻¹)⁻¹ := by
        simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      change ‖((v⁻¹ * w : GLN) : Mat) - 1‖ ≤ α₁ at H
      rw [e, norm_conj_sub_one' hu.inv, norm_inv_sub_one' (hu.mul hw.inv)] at H
      exact H
    · exact hPositive x ν hx hx'
  have hAvg (W : Cfg[S]) :
      averaged S W (j + 1) μ y = avgM (averaged S W j) z μ (hS S) :=
    Mcfg_LogM (hS S) S.mT S.k j (averaged S W j) μ y
  have hFineSize : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k j := by
    have hExp : 2 ≤ S.mT + (S.k - j) := by have := S.one_le_mT; omega
    have hPow := Nat.pow_le_pow_right S.Lpos hExp
    have hL := L_eq S
    have h3 := S.three_le_L
    rw [nn, ← L_eq]
    nlinarith only [hL, h3, hPow]
  have hCloseParent := ratio_on_layer S U₀ U hData (Nat.succ_le_of_lt hj) y μ hParent
  rw [hAvg U, hAvg U₀] at hCloseParent
  have h := straddling_in_local_fields exteriorRight hLocal V₀ V z μ α₀ α₁ hFineSize hV₀ hV hα₀
    (by simpa only [← L_eq S] using hSmall)
    (by simpa only [← L_eq S] using hPlaq)
    (by simpa only [← L_eq S] using hα₁bound)
    hP₀ hP (by simpa only [heInt] using axis_at_interior_parent S U₀ U hAx hj interior hIn)
    (by simpa only [heExt] using hExteriorRatio) hCloseParent b hb₁ hb₂
  simpa only [← L_eq S] using h

/-- The right-exterior form on the actual averaged configurations. -/
theorem retained_interior_straddling_of_level_plaquettes [NeZero N] {G : GaugeGroup N}
    (S : SeqDom) (U₀ U : Cfg[S]) {cax ρG α₀ α₁ : ℝ}
    (hLocal : InteriorStraddlingAt G (hS S) cax ρG)
    (hRM : 5 * S.L ≤ S.R * S.L ^ S.mM) (hAx : InAxialGauge S .mean U₀ U)
    (hData : ∀ c : LBond S,
      ‖((layerData S U c * (layerData S U₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ α₁)
    {j : ℕ} (hj : j < S.k) (y : Level[S,j + 1]) (μ : Fin 4)
    (hIn : levelPoint S (j + 1) y ∈ S.Ω (j + 1))
    (hOut : levelPoint S (j + 1) (y + unit _ μ) ∉ S.Ω (j + 1)) :
    let z := up (hS S) S.mT S.k j y
    let B := twoBlocks z (hS S) μ
    let V₀ := averaged S U₀ j
    let V := averaged S U j
    LocalGaugeField G B V₀ → LocalGaugeField G B V → 0 ≤ α₀ →
    2 * (S.L : ℝ) ^ 2 * α₀ + α₁ ≤ cax →
    2 * α₀ ≤ ρG / (200 * Real.sqrt N * (S.L : ℝ) ^ 2) →
    α₁ ≤ ρG / (24 * Real.pi * (S.L : ℝ)) →
    BlockHolonomies.PlaqBoundHS V₀ B (2 * α₀) →
    BlockHolonomies.PlaqBoundHS V B (2 * α₀) →
    ∀ b : Bond (nn (hS S) S.mT S.k j),
      b.site ∈ block z (hS S) → b.plus ∈ block (nextCentre z (hS S) μ) (hS S) →
      ‖((V.val b * (V₀.val b)⁻¹ : GLN) : Mat) - 1‖ ≤
        (1 + 48 * Real.pi * (S.L : ℝ)) * α₁ + 2 * (S.L : ℝ) ^ 2 * (59 * Real.sqrt N) * α₀ :=
  retained_interior_straddling_of_level_plaquettes_side true S U₀ U hLocal hRM hAx hData hj y μ hIn hOut

end Sequence

end CoreLean.RetainedInteriorStraddling
