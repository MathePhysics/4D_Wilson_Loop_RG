module

public import CoreLean.BGA2
public import CoreLean.NearDataGeom
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
public import CoreLean.WilsonLoop.Core.LocalisedComparison
public import CoreLean.WilsonLoop.Core.TransportedData
public import CoreLean.WilsonLoop.Core.SupportLandau

/-!
# The localised minimiser of the averages of a regular field

Core, `lem:component-weight`, proof of (iv), `eq:minimiser-of-averages` (at the background: `lem:localised-background`(iv), with `d = 0`).  Let `F` be a field
which on a union `Y ⊆ Ω_n` of cubes of the side `M_c a_{n+1}` is regular with the constant `α` and in the axial gauge, and let `X` be the minimal configuration on
the support `Y` of the sequence localised to `Y`, for the averages of `F` of the orders `n + 1` and `n` with the transport factor of the bonds which leave `Ω_{n+1}`.  Then, away from the complement of `Y`,
`X = (e^{ia₀A}F)^w` with `A` of values in `𝔤`, `a_n‖A‖`, `a_n²‖∇_F A‖`, `a_n³‖D^*_F D_F A‖ ≤ C α`, and `w` of values in `G` with `‖w - 1‖ ≤ C α`.

All hypotheses on `F` are on `Y`, so that the statement applies to the gauge field of a pair on a domain and not only to the background.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks DomainSeq SeqDom SequenceAverages SequenceIndex MultiscaleAverages SequenceOperators PairConcrete RetainedGauge RetainedVariational WalkLocal BlockFormDirichlet

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A site at the distance `(22 + 5R₁)L^m` from the complement of `Y` lies in the inner domain of `Y`. -/
theorem Scales.emb_mem_retainedSupportInner {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (m R₁ : ℕ)
    {Y : Finset (Site S.size)} {x : Site S.size} (hx : ∀ z ∉ Y, (22 + 5 * R₁) * S.L ^ m < dinf x z) :
    S.emb x ∈ retainedSupportInner D.toSeqDom m R₁ (S.toTorus Y) := by
  have hη : 0 < eta S.L S.k := eta_pos S.L_pos
  have hLm : (0 : ℝ) < (S.L : ℝ) ^ m := pow_pos (by exact_mod_cast S.L_pos) _
  set a : ℝ := (S.L : ℝ) ^ m * a0 D.toSeqDom with ha
  have haη : a0 D.toSeqDom = eta S.L S.k := rfl
  have ha0 : 0 < a := mul_pos hLm (haη ▸ hη)
  -- the distance of the site from the complement on the torus
  have hd : ∀ u ∉ S.toTorus Y, (22 + 5 * (R₁ : ℝ)) * a < dist (S.emb x) u := fun u hu => by
    obtain ⟨c, hc, huc⟩ := cells_cover (Lattices.sp_pos S.L_pos 0 : 0 < sp S.L S.k 0) u
    obtain ⟨z, rfl⟩ : c ∈ range S.emb := by rw [S.range_emb]; exact hc
    by_contra h
    have h1 := Scales.dinf_le_of_dist_le (S := S) (x := x) (y := z) huc (d := (22 + 5 * R₁) * S.L ^ m)
      ((not_lt.1 h).trans (le_of_eq (by rw [ha, haη]; push_cast; ring)))
    exact absurd h1 (not_le.2 (hx z fun hz => hu (Scales.mem_toTorus.2 ⟨z, hz, huc⟩)))
  obtain ⟨c, hc, hxc⟩ := cells_cover ha0 (S.emb x)
  have hFar : ∀ z ∈ cell a c, ∀ u ∉ S.toTorus Y, (21 + 5 * (R₁ : ℝ)) * a < dist z u := fun z hz u hu => by
    have h1 := hd u hu
    have h2 := dist_triangle4 (S.emb x) c z u
    have h3 : dist (S.emb x) c ≤ a / 2 := hxc
    have h4 : dist c z ≤ a / 2 := by rw [dist_comm]; exact hz
    linarith only [h1, h2, h3, h4]
  exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨⟨hc, fun z hz => by
    by_contra hn
    have h := hFar z hz z hn
    exact absurd h (not_lt.2 ((dist_self z).le.trans (by positivity))), fun z hz u hu => (hFar z hz u hu).le⟩, hxc⟩⟩

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The localised minimiser of the averages of a regular field** (see the module documentation). -/
theorem exists_localised_landau [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.𝔱 = TransportRule.mean S P.hr P.hG → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    ∀ (_ : K.eM₁ ≤ S.mT + S.k) {n : ℕ} (hn : n + 1 ≤ S.k), D.Ω (n + 2) = ∅ →
    ∀ {Y : Finset (Site S.size)}, (∀ hg : eMc + (n + 1) ≤ S.mT + S.k, (S.grid (eMc + (n + 1)) hg).IsUnion Y) → Y ⊆ D.Ω n →
    ∀ {F : GField G S.size} {α : ℝ}, 0 < α → α ≤ c → SupportField.restrict Y F ∈ regularFields D Y P.hG α →
      (∀ x ∈ Y, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1) →
    let X := D.transportedMinimiser P Y n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)
    let F₁ : Config N (SequenceAverages.N0 D.toSeqDom) := ((SupportField.restrict Y F).extend 1).toConfig.cast D.size_eq_N0
    ∃ (A : Form1 N (SequenceAverages.N0 D.toSeqDom)) (w : Site (SequenceAverages.N0 D.toSeqDom) → GLN),
      (∀ μ x, A μ x ∈ G.lie) ∧ (∀ x, w x ∈ G.carrier) ∧ (∀ x, ‖((w x : GLN) : Mat) - 1‖ ≤ C * α) ∧
      ∀ (μ : Fin 4) (x : Site S.size), (∀ z ∉ Y, (2 * S.L ^ (eMc + 2) + 2) * S.L ^ (n + 1) ≤ dinf x z) →
        sp S.L S.k n * ‖A μ (x.cast D.size_eq_N0)‖ ≤ C * α ∧
        (∀ ν, sp S.L S.k n ^ 2 * ‖Dfw (aC D.toSeqDom) F₁ ν (A μ) (x.cast D.size_eq_N0)‖ ≤ C * α) ∧
        sp S.L S.k n ^ 3 * ‖Ds2 (aC D.toSeqDom) F₁ (D1 (aC D.toSeqDom) F₁ A) μ (x.cast D.size_eq_N0)‖ ≤ C * α ∧
        (X.extend 1).toConfig.cast D.size_eq_N0 μ (x.cast D.size_eq_N0) = (AverageHolo.moveC F₁ (aC D.toSeqDom • A)).gauge w μ (x.cast D.size_eq_N0) := by
  intro K hK
  by_cases hL : 3 ≤ L ∧ Odd L
  swap
  · exact ⟨0, fun _ _ => ⟨1, 1, one_pos, one_pos, fun {S} hS => absurd ⟨hS ▸ S.three_le_L, hS ▸ S.odd_L⟩ hL⟩⟩
  obtain ⟨hL3, hLo⟩ := hL
  obtain ⟨m₁, R₁, R₂, ϱ, cL, CL, -, hm₁, hR₁, hR₂, hcL, hCL, HL⟩ :=
    exists_landau_of_close (SeqDom.torus L hLo hL3) hG G.isClosed_mats G.isConnected_carrier 2
  obtain ⟨cs, hcs, Hmix⟩ := exists_norm_fieldAverage_sub_transportedData_le (N := N) hG hr L
  obtain ⟨r₂, C₂, hr₂, hC₂, Hreg⟩ := exists_isRegularData_of_fieldAverage_close hG hr L
  have hrg := regAvgSmallConst_pos G hr.pos hLo.pos
  have hrp := hr.pos
  refine ⟨m₁ + 5 * R₁ + R₂ + ⌈ϱ⌉₊ + K.eM₁ + K.R₂ + 30, fun eMc heMc₀ => ?_⟩
  have hB1 := K.one_le_B₃
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hLo.pos)
  set A₀ : ℝ := max 1 (4 * (59 * Real.sqrt N)) * (L : ℝ) ^ 2 with hA₀
  have hA1 : 1 ≤ A₀ := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hL2
  set T₀ : ℝ := 2 * (L : ℝ) ^ 2 + 2 * A₀ with hT₀
  have hT1 : 1 ≤ T₀ := by linarith only [hT₀, hL2, hA1]
  set Q : ℝ := K.B₃ * (C₂ * T₀) + 4 * A₀ with hQ
  have hX1 : 1 ≤ C₂ * T₀ := one_le_mul_of_one_le_of_one_le hC₂ hT1
  have hX2 : C₂ * T₀ ≤ K.B₃ * (C₂ * T₀) := le_mul_of_one_le_left (zero_le_one.trans hX1) hB1
  have hQ1 : 1 ≤ Q := by linarith only [hQ, hX1, hX2, hA1]
  have hTX : T₀ ≤ C₂ * T₀ := le_mul_of_one_le_left (zero_le_one.trans hT1) hC₂
  have hQT : T₀ ≤ Q := by linarith only [hQ, hTX, hX2, hA1]
  have hQX : C₂ * T₀ ≤ Q := by linarith only [hQ, hX2, hA1]
  have hQA : 4 * A₀ ≤ Q := by linarith only [hQ, hX1, hX2]
  have hQB : K.B₃ * (C₂ * T₀) ≤ Q := by linarith only [hQ, hA1]
  have ha₁ := K.a₁v_pos
  set κ : ℝ := min (min (min cL cs) (min r₂ K.a₁v)) (min (min r (regAvgSmallConst G r L)) 1) with hκ
  have hκ0 : 0 < κ := lt_min (lt_min (lt_min hcL hcs) (lt_min hr₂ ha₁)) (lt_min (lt_min hrp hrg) one_pos)
  refine ⟨κ / Q, CL * Q, div_pos hκ0 (one_pos.trans_le hQ1), mul_pos hCL (one_pos.trans_le hQ1), ?_⟩
  intro S hSL e he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ heM₁ n hn hΩ Y hYu hYΩ F α hα hαc hFr hFax
  obtain ⟨r', hr', hG', 𝔱, e', he', hle, hR, M', a, b⟩ := P
  dsimp only at hPr hPe hPt hPM hPa₀ hPa₁
  obtain rfl := hPr.symm
  obtain rfl := hPe.symm
  obtain rfl := hPM.symm
  obtain rfl := hPa₀.symm
  obtain rfl := hPa₁.symm
  change 𝔱 = TransportRule.mean S hr' hG' at hPt
  subst hPt
  subst hSL
  intro X F₁
  -- the numbers
  have hQα : Q * α ≤ κ := by rw [mul_comm]; exact (le_div_iff₀ (one_pos.trans_le hQ1)).1 hαc
  have hα0 := hα.le
  have k : ∀ {y : ℝ}, y ≤ Q → y * α ≤ κ := fun h => (mul_le_mul_of_nonneg_right h hα0).trans hQα
  have hακ : α ≤ κ := by simpa only [one_mul] using k hQ1
  have hκcL : κ ≤ cL := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκcs : κ ≤ cs := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκr₂ : κ ≤ r₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκa₁ : κ ≤ K.a₁v := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκr : κ ≤ r := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκg : κ ≤ regAvgSmallConst G r S.L := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ1 : κ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hAα0 : 0 ≤ A₀ * α := by positivity
  have hAα : 4 * (A₀ * α) ≤ κ := by rw [← mul_assoc]; exact k hQA
  have hTα : T₀ * α = 2 * ((S.L : ℝ) ^ 2 * α) + 2 * (A₀ * α) := by rw [hT₀]; ring
  have hLα0 : 0 ≤ (S.L : ℝ) ^ 2 * α := by positivity
  have hCTα : 0 ≤ C₂ * (T₀ * α) := by positivity
  have hBa : K.B₃ * K.a₁v < K.a₀v := by
    have h1 := K.two_mul_B₃_mul_a₁v_le
    have h2 : 0 < K.B₃ * K.a₁v := mul_pos (one_pos.trans_le hB1) ha₁
    linarith only [h1, h2]
  -- the sizes of the blocks
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have h3L := S.three_le_L
  have hLp : 0 < S.L := S.L_pos
  have hKR := K.twentyOne_mul_le_R₂
  have hKe2 := K.two_le_eM₁
  have hple : ∀ {a b : ℕ}, a ≤ b → S.L ^ a ≤ S.L ^ b := fun h => Nat.pow_le_pow_right hLp h
  have hblk : ∀ {R₀ m : ℕ}, R₀ + m ≤ eMc → R₀ * S.L ^ m ≤ S.L ^ eMc := fun {R₀ m} h =>
    calc R₀ * S.L ^ m ≤ S.L ^ R₀ * S.L ^ m := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ = S.L ^ (R₀ + m) := (pow_add _ _ _).symm
      _ ≤ _ := hple h
  have hMc : K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ eMc := hblk (by omega)
  have hMc₁ : (R₂ + 1) * S.L ^ m₁ ≤ S.L ^ eMc := hblk (by omega)
  have hTen : ∀ {m : ℕ}, m + 3 ≤ eMc → 10 * S.L ^ m < S.L ^ S.mT := fun {m} h => by
    have h27 : 3 ^ 3 ≤ S.L ^ 3 := Nat.pow_le_pow_left h3L 3
    calc 10 * S.L ^ m < S.L ^ 3 * S.L ^ m := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hLp _)
      _ = S.L ^ (3 + m) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hLe : S.L ≤ S.L ^ eMc := Nat.le_self_pow (by omega) _
  have hRM' : 2 * S.L ≤ 27 * S.L ^ eMc := by omega
  have hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ := (by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _))
  -- the localised sequence with its supports
  set D' : DomainSeq S eMc he' 27 := D.boundarySeq ⟨r, hr', hG', TransportRule.mean S hr' hG', eMc, he', hle, hR, K.M₁, K.a₀v, K.a₁v⟩ Y n hn with hD'
  have hM₁ : 0 < K.M₁ := pow_pos hLp _
  have hgr : eMc + 1 ≤ S.mT + S.k := by omega
  have hYn := hYu (by omega)
  have hYu' : (S.grid (eMc + 1) hgr).IsUnion Y := hYn.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  have hm₁k : m₁ ≤ S.mT + S.k := by omega
  let WK : D'.Support K.eM₁ heM₁ K.R₂ := localisedSeqSupport (D := D) (heMc_le := hle) (hR := hR)
    (hYu'.of_dvd (Scales.grid_side_dvd _ _ (by omega))) (fun _ => hYu') hM₁ hMc
  let Wm : D'.Support m₁ hm₁k (R₂ + 1) := localisedSeqSupport (D := D) (heMc_le := hle) (hR := hR)
    (hYu'.of_dvd (Scales.grid_side_dvd _ _ (by omega))) (fun _ => hYu') hM₁ hMc₁
  have hsub : ∀ i, D'.Ω i ⊆ D.Ω i := fun i => boundarySeq_Ω_subset i
  have hD'2 : ∀ i, n + 2 ≤ i → D'.Ω i = ∅ := fun i hi => Finset.subset_empty.1 ((hsub i).trans ((D.Ω_anti hi).trans_eq hΩ))
  have hcol : SupportCollar D'.toSeqDom (Site.cast D'.size_eq_N0 '' (Y : Set (Site S.size))) := WK.supportCollar hR2
  have hΩ1 : D'.Ω 1 ⊆ Y := WK.Ω_one_subset
  set U := SupportField.restrict Y F with hU
  have hUF : ∀ E : GField G S.size, EqOnBondsIn Y (U.extend E) F := fun E b hb => SupportField.extend_of_mem E U hb
  have hUe : U.extend F = F := SupportField.extend_restrict F
  have hFr' : U ∈ regularFields D' Y hG' α := ⟨fun j hj p hp => hFr.1 j hj p (plaquettesIn_mono (Finset.inter_subset_inter_left (hsub j)) hp),
    fun j hj b hb hb' => hFr.2 j hj b hb (bondsIn_mono (hsub j) hb')⟩
  -- the mixed data of the averages of `F`
  set V' : Data G S := transportedData S hr' (TransportRule.mean S hr' hG') (D.Ω (n + 1)) n hn (fieldAverage S hr' (n + 1) hn F) (fieldAverage S hr' n hnk F) with hV'
  have hcase : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, i ≤ n ∨ i = n + 1 := fun i hi b hb => by
    by_contra h
    have h2 := (D'.mem_layerBonds.1 hb).1
    rw [hD'2 i (by omega)] at h2
    exact h2.elim (Finset.notMem_empty _) (Finset.notMem_empty _)
  have hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ Y → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ Y →
      ‖((fieldAverage S hr' i hi (U.extend F) b.1 b.2 : GLN) : Mat) - (V' i b.1 b.2 : GLN)‖ ≤ A₀ * α := by
    intro i hi b hb h1 h2
    rw [hUe]
    obtain ⟨h0, h3, h4⟩ := D'.mem_layerBonds.1 hb
    rcases hcase i hi b hb with h | rfl
    · have h10 : (S.L : ℝ) ^ 2 * α ≤ cs := (k (by linarith only [hQT, hT₀, hA1, hL2])).trans hκcs
      have h8 : (S.cells i hi).centre b.2 ∈ D.Ω n ∩ Y := Finset.mem_inter.2 ⟨hYΩ h1, h1⟩
      have h9 : (S.cells i hi).centre (b.2 + unit _ b.1) ∈ D.Ω n ∩ Y := Finset.mem_inter.2 ⟨hYΩ h2, h2⟩
      refine le_of_le_of_eq (Hmix rfl D (by omega) n hn hΩ (fun _ => hYn.of_dvd (Scales.grid_side_dvd _ _ (by omega))) hFax hα0 h10
        (fun j _ hj x ν ρ hx => by
          have h7 := plaqDev_extend_le_of_mem_regularFields D hG' hα0 hFr F (hj.trans hn) (hx.trans (Finset.inter_comm _ _).le)
          rwa [hUe] at h7) h b.1 b.2 h8 h9) ?_
      rw [hA₀]
      ring
    · rw [hV', transportedData_succ (Scales.mem_bondsMeeting.2 (h0.imp (fun h => hsub _ h) fun h => hsub _ h)), sub_self, norm_zero]
      exact hAα0
  have hVreg : IsRegularData hr' D' Y V' (C₂ * (T₀ * α)) :=
    Hreg rfl (D := D) (D' := D') hRM' hsub WK (by omega) (by omega) subset_rfl hα0 hFr.1 F V' hAα0 hdev
      (by linarith only [hTα, hAα0]) (by linarith only [hTα, hLα0]) ((k hQT).trans hκr₂)
  -- the localised minimiser
  have hCTa : C₂ * (T₀ * α) ≤ K.a₁v := by rw [← mul_assoc]; exact (k hQX).trans hκa₁
  have hWL : D'.ContainsLayerBlocks Y := WK.containsLayerBlocks hRM' hR2
  have hWO : D'.ContainsΩOneBonds Y := WK.containsΩOneBonds (by omega : 0 < K.R₂)
  have hO : MinimalOrbit hr' D' Y hG' K.a₀v K.a₁v K.B₃ :=
    hK D' ⟨rfl, by omega, hMc.trans (Nat.le_mul_of_pos_left _ (by omega)), hTen (by omega)⟩ heM₁ WK
  have hXeq : X = axialMinimiser hr' D' Y hG' (TransportRule.mean S hr' hG') K.a₀v K.a₁v V' :=
    transportedMinimiser_eq_axialMinimiser hRM' hWL hWO hO ha₁.le K.a₀v_pos.le K.a₀v_le_regAvgSmallConst _ _
  obtain ⟨hmin, hXax⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := TransportRule.mean S hr' hG') hRM' hWL hWO hO ha₁.le (hVreg.mono hCTa)
  have hXreg := axialMinimiser_mem_regularFields (𝔱 := TransportRule.mean S hr' hG') hRM' hWL hWO hO hCTα hCTa hVreg
  have hXcr := hmin.isCritical (by omega) (WK.supportCollar hR2) K.a₀v_pos K.a₀v_le_regAvgSmallConst hBa K.B₃_mul_a₁v_le_criticalMarginConst
    (regularFields_mono (mul_le_mul_of_nonneg_left hCTa (zero_le_one.trans hB1)) hXreg)
  rw [← hXeq] at hXax hXreg hXcr
  replace hXreg : X ∈ regularFields D' Y hG' (Q * α) := regularFields_mono (by
    have h1 := mul_le_mul_of_nonneg_right hQB hα0
    linarith only [h1]) hXreg
  have hUreg : U ∈ regularFields D' Y hG' (Q * α) := regularFields_mono (le_mul_of_one_le_left hα0 hQ1) hFr'
  have hQα0 : 0 < Q * α := mul_pos (one_pos.trans_le hQ1) hα
  have hQg := hQα.trans hκg
  -- the reblocked sequence
  have hme : m₁ ≤ eMc := by omega
  set D'' := D'.reblock m₁ hme with hD''
  have hRM'' : 2 * S.L ≤ 27 * S.L ^ (eMc - m₁) * S.L ^ m₁ := hRM'.trans_eq (DomainSeq.reblock_mul_pow S hme 27).symm
  have hcol'' : SupportCollar D''.toSeqDom (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size))) := hcol
  have hmT : m₁ ≤ D'.toSeqDom.mM := hme
  have hWW : (retainedBaseReblock D'.toSeqDom m₁ hmT (retained_base_cells hmT)).ef ⁻¹' S.toTorus Y = Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size)) := D''.ef_preimage_toTorus Y
  have hscv : ∀ Z : SupportField G Y, supportedConfigValue D''.toSeqDom (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size))) (Z.toSupported D''.toSeqDom D''.size_eq_N0) =
      (Z.extend 1).toConfig.cast D''.size_eq_N0 := fun Z => SupportField.supportedConfigValue_toSupported D''.toSeqDom D''.size_eq_N0 Z
  -- the axial gauge
  have hax₁ : D''.IsAxialGauge (TransportRule.mean S hr' hG') hr' (U.extend 1) := by
    refine (isAxialGauge_congr (D := D'') hΩ1 (hUF 1)).2 fun x l hl => ?_
    have h1 : l < D.toDomSeq.sc x := hl.trans_le ((D.toDomSeq.mem_iff x _).1 (D.mem_toDomSeq_Ω.2 (hsub _ (Finset.mem_sdiff.1 (D''.mem_sdiff_sc x)).1)))
    exact hFax x (hΩ1 (D'.Ω_anti (by omega : 1 ≤ D''.toDomSeq.sc x) (Finset.mem_sdiff.1 (D''.mem_sdiff_sc x)).1)) l h1
  have hax₂ : D''.IsAxialGauge (TransportRule.mean S hr' hG') hr' (X.extend 1) :=
    (isAxialGauge_congr (D := D'') hΩ1 fun _ hb => SupportField.extend_congr _ _ X hb).1 hXax
  have hch : ∀ Z : SupportField G Y, Z ∈ regularFields D' Y hG' (Q * α) → D''.MeanChains hr' (Z.extend 1) := fun Z hZ =>
    meanChains_of_hasSmallPlaquettes hQα0.le hQg fun i h1 hik =>
      HasSmallPlaquettes.of_mem_regularFields (D := D'') hG' hQα0.le hZ 1 hik ((D''.Ω_anti h1).trans hΩ1)
  have haxial : RetainedGauge.InAxialGauge D''.toSeqDom .mean ((U.extend 1).toConfig.cast D''.size_eq_N0) ((X.extend 1).toConfig.cast D''.size_eq_N0) :=
    inAxialGauge_of_axialOnBlock _ _ _ (axialOnBlock_of_isAxialGauge_mean_of_meanChains hax₁ (hch U hUreg))
      (axialOnBlock_of_isAxialGauge_mean_of_meanChains hax₂ (hch X hXreg))
  -- the data on the layers
  obtain ⟨B, -, hBn, hBd, -⟩ := exists_layerData_exponent hr' hG' (D := D) (D' := D'') hRM'' hcol'' hsub subset_rfl hα0 (hακ.trans hκg) hFr.1 F V' hAα0
    (by linarith only [hAα, hAα0, hκr]) hdev
  have hfib := (toSupported_mem_supported_iff (D := D'') hr' hRM'' hcol'' hG' hQα0.le hQg X).2 ⟨hXreg, hXcr.1.2⟩
  have hdata : ∀ c ∈ retainedLayerBonds D''.toSeqDom (D''.toSeqDom.ef '' (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size)))),
      ‖((layerData D''.toSeqDom ((X.extend 1).toConfig.cast D''.size_eq_N0) c * (layerData D''.toSeqDom ((U.extend 1).toConfig.cast D''.size_eq_N0) c)⁻¹ : GLN) : Mat) - 1‖ ≤
        Q * α := fun c hc => by
    have h1 := hfib.1 c hc
    rw [hscv] at h1
    rw [h1, ← hBd c hc, mul_inv_cancel_right]
    have h2 : ‖Complex.I • B c‖ ≤ 2 * (A₀ * α) := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact (norm_le_pi_norm B c).trans hBn
    refine (RetainedSmallField.norm_exp_sub_one_le_two (h2.trans (by linarith only [hAα, hAα0, hκ1]))).trans ?_
    have h3 := mul_le_mul_of_nonneg_right hQA hα0
    linarith only [h2, h3]
  -- the Landau representation
  have hϱ : ϱ ≤ ((27 * S.L ^ eMc : ℕ) : ℝ) :=
    (Nat.le_ceil ϱ).trans (Nat.cast_le.2 (((Nat.lt_pow_self S.one_lt_L).le.trans (hple (by omega : ⌈ϱ⌉₊ ≤ eMc))).trans (Nat.le_mul_of_pos_left _ (by omega))))
  have H₁ := HL D'.toSeqDom rfl hmT hϱ (hTen (by omega)) (S.toTorus Y) ((Wm.reblock hme).retainedSupportWideCollar (Nat.lt_succ_self R₂)) _ hWW
  have H₂ := H₁ (U.toSupported D''.toSeqDom D''.size_eq_N0) (X.toSupported D''.toSeqDom D''.size_eq_N0) (Q * α) hQα0 (hQα.trans hκcL)
    ((supportedRegularField_toSupported_iff (D := D'') hG' _ U hQα0.le).2 hUreg) ((supportedRegularField_toSupported_iff (D := D'') hG' _ X hQα0.le).2 hXreg)
    _ _ (hscv U) (hscv X) haxial hdata
  obtain ⟨A, w, hA, hw, hw1, hAv, hAd, hXm⟩ := H₂
  have hC : CL * (Q * α) = CL * Q * α := (mul_assoc _ _ _).symm
  rw [hC] at hAv hAd hw1
  refine ⟨A, w, hA, hw, hw1, fun μ x hx => ?_⟩
  -- a site within one step of `x` lies in the inner domain and in `Ω'_n`
  have hnear : ∀ y : Site S.size, dinf x y ≤ 1 → S.emb y ∈ retainedSupportInner D''.toSeqDom m₁ R₁ (S.toTorus Y) ∧ y ∈ D'.Ω n := fun y hy => by
    have h1 : ∀ z ∉ Y, 2 * S.L ^ (eMc + 2) * S.L ^ n + S.L ^ eMc < dinf y z := fun z hz => by
      have h2 := hx z hz
      have h3 := dinf_triangle x y z
      have h4 : 2 * S.L ^ (eMc + 2) * S.L ^ n ≤ 2 * S.L ^ (eMc + 2) * S.L ^ (n + 1) := Nat.mul_le_mul_left _ (hple n.le_succ)
      have h5 : 3 * S.L ^ n ≤ S.L ^ (n + 1) := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ h3L
      have h6 : 1 ≤ S.L ^ n := pow_pos hLp _
      have h7 : 2 * S.L ^ (eMc + 2) * (S.L ^ n + S.L ^ n) ≤ 2 * S.L ^ (eMc + 2) * S.L ^ (n + 1) := Nat.mul_le_mul_left _ (by omega)
      have h8 : S.L ^ eMc ≤ 2 * S.L ^ (eMc + 2) * S.L ^ n :=
        ((hple (by omega : eMc ≤ eMc + 2)).trans (Nat.le_mul_of_pos_left _ two_pos)).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _))
      rw [mul_add] at h7
      rw [add_mul] at h2
      omega
    refine ⟨Scales.emb_mem_retainedSupportInner D'' m₁ R₁ fun z hz => ?_, ?_⟩
    · have h2 : (22 + 5 * R₁) * S.L ^ m₁ ≤ S.L ^ eMc := hblk (by omega)
      have h3 := h1 z hz
      omega
    · have hyY : y ∈ Y := by
        by_contra h
        have h2 := h1 y h
        rw [dinf_self] at h2
        exact absurd h2 (Nat.not_lt_zero _)
      rw [hD', boundarySeq_Ω, minimalΩ_of_le n.le_succ]
      refine Finset.mem_inter.2 ⟨hYΩ hyY, mem_minimalDomain_of_distGE (Nat.add_le_add he' hnk) (distGE_singleton_right_iff.2 fun z hz => ?_)⟩
      have h2 := h1 z (Finset.mem_compl.1 hz)
      have h3 := minimalDepth_add_pow_le (S := S) (eMc := eMc) (M₁ := K.M₁) (hple (by omega)) n
      rw [dinf_comm]
      change minimalDepth S eMc K.M₁ n ≤ dinf y z - 1
      omega
  have hef : ∀ y : Site S.size, D''.toSeqDom.ef (y.cast D''.size_eq_N0) = S.emb y := fun y => by rw [D''.ef_eq_emb, Site.cast_symm_cast]
  obtain ⟨hx1, hx2⟩ := hnear x (by rw [dinf_self]; exact Nat.zero_le _)
  have hx3 := (hnear (x + unit _ μ) (by simpa only [one_smul] using RetainedSmallField.dinf_add_nsmul_unit_le x 1 μ)).1
  have hxb : x.cast D''.size_eq_N0 ∈ bondsOf (D''.toSeqDom.ef ⁻¹' retainedSupportInner D''.toSeqDom m₁ R₁ (S.toTorus Y)) μ := by
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, hef]; exact hx1
    · rw [mem_preimage, ← Site.cast_add_unit, hef]; exact hx3
  have hxΩ : D''.toSeqDom.ef (x.cast D''.size_eq_N0) ∈ D''.toSeqDom.Ω n := by rw [hef]; exact D''.emb_mem_toSeqDom_Ω.2 hx2
  have hd := hAd n hnk μ _ hxΩ hxb
  refine ⟨?_, hd.1, hd.2, hXm μ _ hxb⟩
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (hAv μ (x.cast D''.size_eq_N0))
  rw [CoreLean.WalkFamilies.vectorBlockSpacing_eq_sp]
  exact D''.toSeqDom.sp_mono ((D''.toSeqDom.toDomSeq.mem_iff _ _).1 (D''.toSeqDom.mem_toDomSeq_Ω.2 hxΩ))

end MinimiserConstants

end WilsonLoop

end CoreLean

end
