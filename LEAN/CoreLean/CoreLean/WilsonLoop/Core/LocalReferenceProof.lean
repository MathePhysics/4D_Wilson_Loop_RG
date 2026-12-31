module

public import CoreLean.WilsonLoop.Core.LocalReference
public import CoreLean.WilsonLoop.Core.BoxGaugeRegular
public import CoreLean.RetainedBasePairSetting
public import CoreLean.WilsonLoop.Core.PairSpaceBridge
public import CoreLean.WilsonLoop.Core.MinimiserLocality

/-!
# A regular field as a reference field

Core, `lem:local-reference`(i) and `prop:landau-variants`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks RetainedGauge WalkLocal Transports LatticePaths Lattices

variable {N : ℕ} {G : GaugeGroup N} {r : ℝ} {L : ℕ}

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT}

/-- Restrict the three estimates of `eq:local-reference-cube` to a cube of the torus. -/
theorem IsCoverGauge.unitGaugeOfCover {j q : ℕ} {x₀ : Site S.size} {t : ℝ}
    {U : Config N S.size} {u : CoverSite → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {A : Fin 4 → CoverSite → Matrix (Fin N) (Fin N) ℂ}
    (h : IsCoverGauge S G j t (Box (fun i ↦ (x₀ i).val) q) U u A)
    (ht : 0 ≤ t) (hq : q < S.size) :
    HasUnitGaugeOn G (S.spacing 0) (S.spacing j) U (Cubes.box x₀ fun _ ↦ q) (3 * t) := by
  classical
  have hz := fun x (hx : x ∈ Cubes.box x₀ fun _ ↦ q) ↦
    h.gauge_mem (cubeLift x₀ x) (cubeLift_mem hx)
  refine ⟨fun x ↦ if hx : x ∈ Cubes.box x₀ fun _ ↦ q then ⟨_, hz x hx⟩ else 1,
    fun μ x ↦ A μ (cubeLift x₀ x), ⟨t, ht⟩, ⟨t, ht⟩, ⟨t, ht⟩,
    by change t + t + t ≤ 3 * t; linarith, fun b hb ↦ ?_, fun x μ ν hp ↦ ?_,
    fun b hb ↦ h.norm_Ds2_D1_le le_rfl (fun _ h' ↦ h') hq hb⟩
  · obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb
    refine ⟨h.form_mem _ _, ?_, (h.bounds _ _ (cubeLift_mem hx)).1⟩
    have heq := h.gauge_eq b.1 _ (cubeLift_mem hx)
      (by rw [show cubeLift x₀ b.2 + coverUnit b.1 = _ from (cubeLift_add_unit hq hx b.1).symm]
          exact cubeLift_mem hx')
    rw [ofs_cubeLift, smul_smul] at heq
    simp only [Config.gauge, dite_eq_left hx, dite_eq_left hx', cubeLift_add_unit hq hx]
    exact heq
  · have hx := (plaqCorners_subset_iff.1 hp).1
    rw [gradU_comp_cubeLift A _ hq hx]
    exact (h.bounds ν _ (cubeLift_mem hx)).2.1 μ

private theorem IsCoverGauge.regOnCubeOfCover [NeZero N] [NeZero R] (D : DomainSeq S e he R)
    {j q : ℕ} {c : CoverSite} {t α : ℝ} {U : Config N S.size}
    {u : CoverSite → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {A : Fin 4 → CoverSite → Matrix (Fin N) (Fin N) ℂ}
    (h : IsCoverGauge S G j t (Box c q) U u A)
    (ht : t ≤ q / (S.L : ℝ) ^ j * α) : RegOnCube G S.L U j c q α := by
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.L_pos
  have hb := h.bounds
  rw [← D.a0_toSeqDom, ← D.sp_toSeqDom j] at hb
  have hd := retained_base_cover_log_bounds (S := D.toSeqDom) _ j t A hb
  rw [D.a0_toSeqDom] at hd
  refine ⟨u, fun μ x ↦ (S.spacing 0 : ℂ) • A μ x, h.gauge_mem,
    fun μ z hz hz' ↦ ⟨G.smul_mem_lie (h.form_mem μ z) _, ?_, ?_⟩,
    fun μ ν z hz _ _ _ ↦ ?_, fun _ μ z hz ↦ ?_⟩
  · rw [← LatticePaths.ofs_zero_eq_proj]; exact h.gauge_eq μ z hz hz'
  · exact (le_div_iff₀' (by positivity)).2 ((hd μ z hz).1.trans ht)
  · rw [Nat.mul_comm 2 j, pow_mul]
    exact (le_div_iff₀' (by positivity)).2 (((hd ν z hz).2.1 μ).trans ht)
  · rw [Nat.mul_comm 3 j, pow_mul]
    exact (le_div_iff₀' (by positivity)).2
      ((hd μ z (hz z (by simp [supZ]))).2.2.trans ht)

/-- The cube and its collar in the proof of `lem:local-reference`(i). The bound `d` is
an upper bound for the side of the enclosing grid cube in units of the layer. -/
theorem localReferenceGauge [NeZero N] (hG : G.LieInput) {m R₁ : ℕ}
    (hL : 3 ≤ L) (ho : Odd L) (hs : 2 ≤ R₁ * L ^ m)
    (hbox : RetainedBoxGaugeTheorem hG L m R₁) :
    ∃ c B : ℝ, 0 < c ∧ 0 ≤ B ∧ ∀ {S : Scales}, S.L = L →
      ∀ {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R)
        {W : Finset (Site S.size)} {α : ℝ} {U : SupportField G W},
      0 ≤ α → U ∈ regularFields D W hG α → ∀ {j : ℕ}, j ≤ S.k →
      ∀ {z₀ : CoverSite} {q d : ℕ}, 0 < q →
      q + 2 * S.L ^ (m + j) ≤ d * S.L ^ j → d * ((S.L : ℝ) ^ 3 * α) ≤ c →
      (∀ z ∈ Box z₀ q, ∀ y : Site S.size, dinf y (ofs 0 z) ≤ (R₁ + 2) * S.L ^ (m + j) →
        y ∈ W ∩ D.Ω (j - 1)) →
      ∃ (t : ℝ) (u : CoverSite → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (A : Fin 4 → CoverSite → Matrix (Fin N) (Fin N) ℂ),
        0 ≤ t ∧ t ≤ B * d * ((S.L : ℝ) ^ 3 * α) ∧
        IsCoverGauge S G j t (Box z₀ q) (U.extend 1).toConfig u A := by
  obtain ⟨c, B, hc, hB, H⟩ := hbox hL ho hs
  refine ⟨c, B, hc, hB, ?_⟩
  intro S hSL e R he _ D W α U hα hU j hj z₀ q d hq hd hc' hregion
  subst hSL
  obtain ⟨P, hcube, -, hside, hin, hnear⟩ :=
    CoverGridBox.exists_cube_of_corner (S.odd_L.pow (n := m + j)) z₀ hq (m := 2) le_rfl
  have hM : P.cells 0 * S.L ^ m ≤ d := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos S.L_pos j)
    rw [mul_assoc, ← pow_add]
    exact hside.trans (max_le hd (by omega))
  have hnear' : ∀ z ∈ P.fineSites (S.L ^ (m + j)) (R₁ * S.L ^ (m + j)),
      reduceCover (SequenceAverages.N0 D.toSeqDom) z ∈
        (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) ∩ D.toSeqDom.toDomSeq.Ω (j - 1) := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := hnear _ _ hz
    rw [D.image_cast_inter_toDomSeq_Ω, reduceCover_eq_cast_ofs D.size_eq_N0]
    exact Set.mem_image_of_mem _
      (hregion w hw _ ((dinf_ofs_le hzw).trans (by ring_nf; exact le_rfl)))
  have hreg := (retainedBaseFieldBounds_extend_iff hα U 1).2 hU
  have hlocal := retained_base_cover_field_bounds (S := D.toSeqDom) hG hα hreg hj hnear'
  have hMd : ((P.cells 0 * S.L ^ m : ℕ) : ℝ) ≤ d := by exact_mod_cast hM
  have hβ : 0 ≤ (S.L : ℝ) ^ 3 * α := by positivity
  obtain ⟨u, A, hu, hA, heq, hb⟩ := H S.k j hj P (P.cells 0 * S.L ^ m)
    (fun μ ↦ by rw [hcube μ]) ⟨0, rfl⟩
    (fun μ z ↦ ((U.extend 1).toConfig.cast D.size_eq_N0) μ (reduceCover _ z))
    _ hβ ((mul_le_mul_of_nonneg_right hMd hβ).trans hc')
    (fun μ z _ _ ↦ by
      rw [reduceCover_eq_cast_ofs D.size_eq_N0, Config.cast_apply_cast]
      exact ((U.extend 1) μ _).2) hlocal.1
    (fun i x hx hx' h ↦ hlocal.2 i x hx hx' fun ν hν ↦ ⟨(h ν hν).1.swap, (h ν hν).2.swap⟩)
  have hsub : Box z₀ q ⊆ P.fineSites (S.L ^ (m + j)) (R₁ * S.L ^ (m + j)) :=
    fun z hz ↦ P.fineSites_mono_margin _ (Nat.zero_le _) (hin z hz)
  rw [S.eta_eq_spacing_zero, S.sp_eq_spacing] at hb
  refine ⟨_, fun z ↦ (u z)⁻¹, A, ?_, ?_, fun z hz ↦ G.carrier.inv_mem (hu _ (hsub hz)), hA,
    fun μ z hz hz' ↦ ?_, fun μ z hz ↦ hb μ z (hin z hz)⟩
  · positivity
  · gcongr
  · have h := heq μ z (hsub hz) (hsub hz')
    rw [reduceCover_eq_cast_ofs D.size_eq_N0, Config.cast_apply_cast, S.eta_eq_spacing_zero] at h
    rw [inv_inv]
    exact h

/-- The collar lies in the region of the field and in the preceding domain
(Core, `lem:local-reference`(i), `eq:separation`). -/
private theorem localReferenceRegion {m R₁ eMc n eM : ℕ} {heMc : eMc ≤ S.mT}
    {𝔖 : LocalisedSetting he R heMc 27} {heM : eM + n ≤ S.mT + S.k}
    {Y₀ : Finset (Site S.size)} {M₁ : ℕ}
    (h : 𝔖.IsRefinement M₁ n (S.grid (eM + n) heM) Y₀)
    (hMc : S.L * (R₁ + 1) * S.L ^ m ≤ S.L ^ eMc) (hL : 28 ≤ S.L)
    (hM : eMc ≤ eM) (he' : eMc ≤ e) (hR : 27 ≤ R)
    {j : ℕ} (hj : j ≤ S.k) {x y : Site S.size} (hx : x ∈ 𝔖.Y) (hxj : x ∈ 𝔖.D.Ω j)
    (hd : dinf y x ≤ (R₁ + 3) * S.L ^ (m + j)) :
    y ∈ 𝔖.X ∩ 𝔖.D.Ω (j - 1) := by
  have h₁ : (R₁ + 3) * S.L ^ m ≤ S.L ^ eMc := by
    apply le_trans _ hMc
    apply Nat.mul_le_mul_right
    rw [mul_add, mul_one]
    have := Nat.le_mul_of_pos_left R₁ S.L_pos
    omega
  rw [pow_add, ← mul_assoc] at hd
  refine mem_inter.2 ⟨h.siteNbhd_subset_X (s := S.L ^ eMc * S.L ^ j) ?_
    (mem_siteNbhd.2 ⟨x, h.Y_subset hx, hd.trans (Nat.mul_le_mul_right _ h₁)⟩), ?_⟩
  · rw [Scales.grid_side, ← pow_add]
    exact Nat.pow_le_pow_right S.L_pos (Nat.add_le_add hM (DomainSeq.le_of_mem_Ω h.Ω_succ hxj))
  · have h₂ : (R₁ + 3) * S.L ^ m * S.L ≤ R * S.L ^ e := by
      calc
        _ ≤ 3 * (S.L * (R₁ + 1) * S.L ^ m) := by
          calc
            _ ≤ 3 * (R₁ + 1) * S.L ^ m * S.L := by gcongr; omega
            _ = _ := by ring
        _ ≤ R * S.L ^ e := Nat.mul_le_mul (by omega)
          (hMc.trans (Nat.pow_le_pow_right S.L_pos he'))
    rcases j with _ | _ | i
    · exact 𝔖.D.Ω_zero ▸ mem_univ _
    · exact 𝔖.D.Ω_zero ▸ mem_univ _
    by_contra hy
    have hsep := 𝔖.D.sep (i + 1) (Nat.succ_pos i) (by omega) y (mem_compl.2 hy) x hxj
    rw [pow_succ' S.L (i + 1), ← mul_assoc] at hd
    have := hd.trans (Nat.mul_le_mul_right _ h₂)
    omega

namespace MinimiserConstants

/-- **`lem:local-reference`(i)** (Core): for a compact connected group, `L ≥ 28`, and the numbers
`K` of `thm:minimiser` beyond some thresholds, there are numbers `R₁ ≤ R₂`, `c'₅ > 0` and `B'₂ ≥ 0`
(in the Core those of `prop:landau-variants`), such that for every block size `M_c = L^{eMc}` with
the first condition `L(R₂ + 1)M₁ ≤ M_c` of `eq:layer-condition` a regular gauge field is a
reference field, with `c_R = c'₅/(22L³M_c)` and `C_R = 9B'₂L³R₁M₁`.

The Core assumes `L ≥ 28` from `sec:small-field` on, and `prop:landau-variants` rests on it by
`thm:landau-gauge` and `thm:landau-operators`.

As in the Core, `C_R` does not depend on `M_c`, and the proof of (i) reads no other condition on
`M_c`.  The Core fixes `M₁` and `R₁` with `L` and `G`; here `M₁`, as `R₂`, belongs to `K`, and `R₁`,
`c'₅` and `B'₂` are chosen after `K`.

The proof (Core): a cube at the scale `a_j` near `Ω_j`, with the collar of the width `R₁M₁a_j`, lies
in `Ω_{j-1}`, where `eq:local-reference` holds with `L³α` in the units of `a_j`.  So
`prop:landau-variants` gives the gauges, for the cubes of the units with `M' = 3M₁` and for those of
the class with `M' ≤ 22M_c`. -/
theorem eventually_exists_isLocalReferenceConstants [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ (R₁ : ℕ) (c₅ B₂ : ℝ), R₁ ≤ K.R₂ ∧ 0 < c₅ ∧ 0 ≤ B₂ ∧
      ∀ eMc : ℕ, L * (K.R₂ + 1) * K.M₁ ≤ L ^ eMc →
        K.IsLocalReferenceConstants hG eMc (c₅ / (22 * (L : ℝ) ^ 3 * (L : ℝ) ^ eMc))
          (9 * B₂ * (L : ℝ) ^ 3 * R₁ * K.M₁) := by
  by_cases ho : Odd L
  swap
  · exact Filter.Eventually.of_forall fun K ↦
      ⟨0, 1, 0, Nat.zero_le _, one_pos, le_rfl, fun eMc _ ↦
        ⟨by have : 0 < (L : ℝ) := by exact_mod_cast K.L_pos
            positivity, by positivity, fun {S} h ↦ absurd (h ▸ S.odd_L) ho⟩⟩
  obtain ⟨m₀, hbox⟩ := retained_landau_box_at_least (SeqDom.torus L ho (by omega)) G hG
    G.isClosed_mats G.isConnected_carrier
  refine eventually_orbitRegime_iff.2 ⟨⟨m₀, 21 * L, fun _ _ ↦ 1, fun _ _ ↦ one_pos⟩,
    fun K hK _ ↦ ?_⟩
  obtain ⟨c, B, hc, hB, H⟩ := localReferenceGauge hG (by omega : 3 ≤ L) ho
    (m := K.eM₁) (R₁ := K.R₂) K.two_le_R₂_mul_M₁ (hbox _ _ hK.e₀_le hK.R₀_le)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast K.L_pos
  have hL₀ : (0 : ℝ) < L := by linarith only [hLr]
  have hRM : (1 : ℝ) ≤ K.R₂ * (K.M₁ : ℝ) := by
    exact_mod_cast (show 1 ≤ K.R₂ * K.M₁ from le_trans (by decide) K.two_le_R₂_mul_M₁)
  refine ⟨K.R₂, c, B + 1, le_rfl, hc, by positivity, fun eMc hMc ↦
    ⟨by positivity, by positivity, ?_⟩⟩
  intro S hSL e R he heMc 𝔖 hme hR n hn _ eM heM hM Y₀ h𝔖 _ α hα hsmall U hU
  subst hSL
  have : NeZero R := ⟨by omega⟩
  have h₁ : K.M₁ ≤ S.L ^ eMc :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos S.L_pos (Nat.succ_pos K.R₂))).trans hMc
  have hbudget : ((22 * S.L ^ eMc : ℕ) : ℝ) * ((S.L : ℝ) ^ 3 * α) ≤ c := by
    rw [le_div_iff₀ (by positivity)] at hsmall
    push_cast
    exact le_trans (le_of_eq (by ring)) hsmall
  have hcollar {j : ℕ} (hj : j ≤ S.k) {x y : Site S.size} :=
    localReferenceRegion (x := x) (y := y) (m := K.eM₁) h𝔖 hMc hL (by omega) hme hR hj
  have hbig : 9 * B * (S.L : ℝ) ^ 3 * α ≤
      9 * (B + 1) * (S.L : ℝ) ^ 3 * K.R₂ * K.M₁ * α := by
    rw [mul_assoc _ (K.R₂ : ℝ) (K.M₁ : ℝ)]
    apply mul_le_mul_of_nonneg_right _ hα
    exact (by gcongr; linarith only [hB] : 9 * B * (S.L : ℝ) ^ 3 ≤
      9 * (B + 1) * (S.L : ℝ) ^ 3).trans (le_mul_of_one_le_right (by positivity) hRM)
  refine ⟨regularFields_mono ?_ hU, ?_, ?_⟩
  · rw [mul_assoc _ (K.R₂ : ℝ) (K.M₁ : ℝ)]
    apply le_mul_of_one_le_left hα
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith only [hB]))
        (one_le_pow₀ hLr)) hRM
  · intro j hj z₀ q hq hY
    obtain ⟨-, -, hlo, hhi, hΩ, -⟩ := hq
    change 10 * S.L ^ eMc * S.L ^ j ≤ q at hlo
    change q ≤ 20 * S.L ^ eMc * S.L ^ j at hhi
    have hq₀ : 0 < q := lt_of_lt_of_le (by positivity) hlo
    have hd : q + 2 * S.L ^ (K.eM₁ + j) ≤ 22 * S.L ^ eMc * S.L ^ j := by
      rw [pow_add, ← mul_assoc]
      have hle := Nat.mul_le_mul_right (S.L ^ j) (Nat.mul_le_mul_left 2 h₁)
      rw [K.M₁_def] at hle
      simp only [mul_assoc] at hle hhi ⊢
      omega
    obtain ⟨t, u, A, -, ht, hg⟩ := H rfl 𝔖.D hα hU hj hq₀ hd hbudget (z₀ := z₀)
      (fun z hz y hy ↦ hcollar hj (hY z hz) (𝔖.Ω_subset _ (hΩ z hz).1) (by
        rw [ofs_zero_eq_proj] at hy
        exact hy.trans (Nat.mul_le_mul_right _ (by omega))))
    refine hg.regOnCubeOfCover 𝔖.D (ht.trans ?_)
    have hq' : 10 * (S.L : ℝ) ^ eMc ≤ q / (S.L : ℝ) ^ j :=
      (le_div_iff₀ (by positivity)).2 (by exact_mod_cast hlo)
    refine le_trans ?_ (mul_le_mul hq' hbig (by positivity) (by positivity))
    push_cast
    linarith only [show 0 ≤ B * (S.L : ℝ) ^ eMc * (S.L : ℝ) ^ 3 * α by positivity]
  · intro x hx
    let j := 𝔖.D.toDomSeq.sc x
    have hj : j ≤ S.k := 𝔖.D.toDomSeq.sc_le x
    have hxj : x ∈ 𝔖.D.Ω j := 𝔖.D.toDomSeq.mem_sc x
    let x₀ : Site S.size := fun μ ↦ x μ - ((2 * S.L ^ j : ℕ) : ZMod S.size)
    let q := 2 * (2 * S.L ^ j) + 1
    have hsub : 𝔖.D.unitCube x ⊆ Cubes.box x₀ fun _ ↦ q := by
      intro y hy
      refine Cubes.mem_box.2 fun μ ↦ ?_
      obtain ⟨v, hv, heq⟩ := Cubes.cd_sub_le_iff.1
        (dinf_le_iff.1 ((𝔖.D.mem_unitCube).1 hy) μ)
      change v.natAbs ≤ 2 * S.L ^ j at hv
      refine Cubes.mem_arc_iff_exists_int.2 ⟨v + (2 * S.L ^ j : ℕ), by omega,
        by unfold q; omega, ?_⟩
      rw [heq]
      unfold x₀
      push_cast
      ring
    have hj₀ := pow_pos S.L_pos j
    have hwidth : 10 * S.L ^ j ≤ S.L ^ (K.eM₁ + j) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ K.ten_le_M₁
    have hq : q < S.size := by
      have hw : S.L ^ (K.eM₁ + j) ≤ S.L ^ (S.mT + S.k) :=
        Nat.pow_le_pow_right S.L_pos
          (Nat.add_le_add (((Nat.pow_le_pow_iff_right S.one_lt_L).1 h₁).trans heMc) hj)
      unfold Scales.size q
      omega
    have hd : q + 2 * S.L ^ (K.eM₁ + j) ≤ 3 * K.M₁ * S.L ^ j := by
      rw [K.M₁_def, mul_assoc 3, ← pow_add]
      unfold q
      omega
    have hbud : ((3 * K.M₁ : ℕ) : ℝ) * ((S.L : ℝ) ^ 3 * α) ≤ c := by
      exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show
        3 * K.M₁ ≤ 22 * S.L ^ eMc by omega)) (by positivity)) hbudget
    obtain ⟨t, u, A, ht₀, ht, hg⟩ := H rfl 𝔖.D hα hU hj (Nat.succ_pos _) hd hbud
      (z₀ := fun i ↦ (x₀ i).val) (by
        intro z hz y hy
        have hz' := ofs_mem_box (x₀ := x₀) (q := q) hz
        have hdist := dinf_le_iff.2 (Cubes.near_iff.1 (Cubes.near_of_mem_box
          (fun _ ↦ le_rfl) hz' (hsub (DomainSeq.self_mem_unitCube _))))
        apply hcollar hj hx hxj
        rw [show K.R₂ + 3 = K.R₂ + 2 + 1 by omega, add_mul, one_mul]
        exact (dinf_triangle _ _ _).trans (Nat.add_le_add hy (hdist.trans (by unfold q; omega))))
    refine ((hg.unitGaugeOfCover ht₀ hq).mono_set hsub).mono ?_
    refine (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
    push_cast
    have hB' : B ≤ (B + 1) * K.R₂ := (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast K.R₂_pos))
    exact le_trans (le_of_eq (by ring))
      (show 9 * (S.L : ℝ) ^ 3 * K.M₁ * α * B ≤ _ from
        (mul_le_mul_of_nonneg_left hB' (by positivity)).trans_eq (by ring))

end MinimiserConstants

end CoreLean.WilsonLoop
