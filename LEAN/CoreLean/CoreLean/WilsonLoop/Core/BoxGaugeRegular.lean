module

public import CoreLean.RetainedLandauBox
public import CoreLean.RetainedMinimalOrbitHolder
public import CoreLean.WilsonLoop.Core.BoxFrameCover
public import CoreLean.WilsonLoop.Core.BoxGaugeCube
public import CoreLean.WilsonLoop.Core.MinimalOrbitRegular
public import CoreLean.WilsonLoop.Core.SupportBridge

/-!
# The gauge of a regular configuration on a box

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:box-gauge`: on a cube `□` of side at most
`104 M a_n`, with its neighbourhood in the support and in `Ω_n`, a minimal configuration `U` for
data regular with `ε₁` is `e^{ia₀A}` in a gauge, where `A` is bounded with its first differences,
`D*D A` and the Hölder quotients of the first differences, in the unit `a_n`, by a constant times
`M ε₁`.

## Implementation notes

* **Regular configurations.**  The Core applies `thm:minimiser`(iv).  Its proof (upstream's
  `retained_minimal_orbit_cover_clauses_on`) uses of the minimal configuration only that it lies in
  `𝔘(B₃ε₁)`.  So the theorem is stated for every configuration of `𝔘(α)`, with `α` in the place of
  `B₃ε₁`, and the lemma is the case of a minimal configuration (`exists_boxGauge_of_isMinimal`).
  The constant `108 M B₃ε₁` of the Core becomes `B M α`, and the condition `ε₁ ≤ a^v₁R₂M₁/(54M)`
  becomes `M α ≤ c`, where `B` and `c` depend on `G` and `L` only.
* **The block size.**  The Core uses `(2R₂ + 1)M₁ ≤ 3M/L` for the numbers of `thm:minimiser`.  Here
  `M ≥ L^{m₀}` gives `(4R₂ + 2)M₁ ≤ M/L` for the numbers `R₂ = 21 L` and `M₁` of the box theorem
  `prop:landau-variants`, which depend on `G` and `L`.
* **The neighbourhood.**  The distance `M a_n` is enough for the points near `□`, where the Core
  has `8 M a_n`: the index of the larger cube is chosen by the distance of `Ω_j` from `□`
  (`DomainSeq.exists_index_siteNbhd`).  The cube need not be a union of cubes of `π_n`.
* **The torus.**  The Core takes the cubes of `thm:minimiser`(iii), (iv) in the covering space, by
  its fourth remark after the theorem, so that its cube may be larger than the torus.  Here the
  gauge lives on the torus itself, and the cube is smaller than the torus by at least one cell of
  the scale `n`.  A cube which is a union of cubes of `π_n` and not the whole torus in a direction
  has this property.  The gauge on the covering space is
  `exists_isCoverGauge_of_mem_regularFields`.
* **`lem:local-reference`(ii).**  The theorem for `𝔘(α)` is in substance part (ii) of
  `lem:local-reference`: the gauge on a cube of side at most `104 M a_n` for a field with the bounds
  `eq:local-reference`, where `M α` is small.  It is more general in one respect, as the points near
  `□` lie in `Ω_n` and need not lie in the layer `n`; and its conclusion has the bound of `D*D A`
  as well.  Besides the points above on the block size and the torus it asks for more in one
  respect: the bounds hold on a set `W ⊇ Ω₁`, where the Core has them on the neighbourhood `N` of a
  domain `Y'`.

## Main statements

* `exists_boxGauge_of_mem_regularFields`: the gauge for a configuration in `𝔘(α)`.
* `exists_boxGauge_of_isMinimal`: `lem:box-gauge`.

## References

* Core, `lem:box-gauge`, `eq:box-gauge`, `eq:box-gauge-holder`, `lem:local-reference`(ii),
  `thm:minimiser`(iv), `prop:landau-variants`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices LatticePaths RelativeAverage RetainedGauge RetainedVariational

variable {N : ℕ}

/-- **A gauge of a configuration on a set** (Core, `lem:box-gauge`, `eq:box-gauge`,
`eq:box-gauge-holder`): `U^v = e^{ia₀A}` on the bonds of `Λ` with values of `v` in `G` and of `A` in
`𝔤`, where `a_n‖A‖`, `a_n‖A‖ + a_n²‖∇A‖` and `a_n³‖D*D A‖` are at most `t`, and the first
differences of `A` satisfy the Hölder bound with the constant `t' β` for every `0 < β < 1`. -/
structure IsSmallBoxGauge (S : Scales) (G : GaugeGroup N) (n : ℕ) (t : ℝ) (t' : ℝ → ℝ)
    (Λ : Finset (Site S.size)) (U : Config N S.size)
    (v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N S.size) : Prop where
  norm_le : ∀ b ∈ bondsIn Λ, S.spacing n * ‖A b.1 b.2‖ ≤ t
  unitNorm_le : ∀ x, IsInnerSite Λ x → unitNorm 1 A (S.spacing n) x ≤ t
  norm_Ds2_D1_le : ∀ b ∈ innerBondsIn Λ, S.spacing n ^ 3 *
    ‖Ds2 (S.spacing 0 : ℂ) 1 (D1 (S.spacing 0 : ℂ) 1 A) b.1 b.2‖ ≤ t
  isBoxFrame : ∀ β : ℝ, 0 < β → β < 1 → IsBoxFrame S G n β (t' β) Λ U v A

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The gauge of the box on the covering space** (Core, the proof of `lem:box-gauge`): the cube
`□̂` of an index `j ≥ n` around the cube of side `q` with the least corner `x₀`, with a gauge of
`U` on it. -/
theorem exists_isCoverGauge_of_mem_regularFields (hG : G.LieInput) {L : ℕ} (hL : 5 ≤ L) :
    ∃ (m₀ : ℕ) (c B : ℝ), 0 < c ∧ 0 ≤ B ∧
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        (D : DomainSeq S e he R) {M : ℕ}, L ^ m₀ ≤ M → M ≤ S.L ^ e → 27 ≤ R →
      ∀ {n : ℕ}, n ≤ S.k → ∀ {x₀ : Site S.size} {q : ℕ}, 0 < q → q ≤ 104 * (M * S.L ^ n) →
      ∀ {W : Finset (Site S.size)}, D.Ω 1 ⊆ W →
      siteNbhd (Cubes.box x₀ fun _ ↦ q) (M * S.L ^ n) ⊆ W ∩ D.Ω n →
      ∀ {α : ℝ}, 0 ≤ α → M * α ≤ c → ∀ {U : SupportField G W}, U ∈ regularFields D W hG α →
      ∃ (j : ℕ) (P : Set CoverSite) (u : CoverSite → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (A : Fin 4 → CoverSite → Matrix (Fin N) (Fin N) ℂ) (K : ℝ),
        n ≤ j ∧ K ≤ B * (M * α) ∧
        (∀ z : CoverSite, (∀ i, ((x₀ i).val : ℤ) ≤ z i ∧ z i < (x₀ i).val + q) → z ∈ P) ∧
        IsCoverGauge S G j K P (U.extend 1).toConfig u A ∧
        ∀ β : ℝ, 0 < β → β < 1 → ∀ i ν x z, x ∈ P → z ∈ P →
          (∑ μ : Fin 4, (((x μ - z μ).natAbs : ℕ) : ℝ)) ≤ S.L ^ j →
          ‖Dfw (S.spacing 0 : ℂ) (oneC : Config N 8) ν (coverStencil A z i) 0 -
              Dfw (S.spacing 0 : ℂ) (oneC : Config N 8) ν (coverStencil A x i) 0‖ ≤
            InteriorSchauder.CI β * K / S.spacing j ^ 2 *
              ((∑ μ : Fin 4, (((x μ - z μ).natAbs : ℕ) : ℝ)) / S.L ^ j) ^ β := by
  by_cases hodd : Odd L
  swap
  · -- `S.L` is always odd (`Scales.odd_L`), so that the statement is empty for an even `L`
    exact ⟨0, 1, 0, one_pos, le_rfl, fun hSL ↦ absurd (hSL ▸ Scales.odd_L _) hodd⟩
  obtain ⟨mMin, hBox⟩ := retained_landau_box_at_least (SeqDom.torus L hodd (by omega)) G hG
    G.isClosed_mats G.isConnected_carrier
  set m₁ := max mMin 1 with hm₁
  have hL₀ : 0 < L := by omega
  have hM₁ : 5 ≤ L ^ m₁ := hL.trans (Nat.le_self_pow (by omega) L)
  obtain ⟨cBox, BBox, hcBox, hBBox, hcov⟩ := retained_minimal_orbit_cover_clauses_on hG L m₁
    (21 * L) (by omega) hodd (by nlinarith) (hBox m₁ (21 * L) (le_max_left _ _) le_rfl)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL₀
  refine ⟨m₁ + 5, cBox / (106 * L ^ 3), 105 * (2 * BBox * L ^ 3), by positivity, by positivity, ?_⟩
  intro S hSL e he R _ D M hM hMe hR n hn x₀ q hq hq' W hW hΛ α hα hαc U hU
  subst hSL
  have hme : m₁ ≤ e := by
    have := (Nat.pow_le_pow_iff_right S.one_lt_L).1 (hM.trans hMe)
    omega
  set R₂ := 21 * S.L with hR₂
  -- the distance `r a_j` of the neighbourhood of `□̂`
  have hr : (4 * R₂ + 2) * S.L ^ m₁ * S.L ≤ M := by
    refine le_trans ?_ hM
    have h₄ : 4 * R₂ + 2 ≤ S.L ^ 4 := by
      have : 5 ^ 3 ≤ S.L ^ 3 := Nat.pow_le_pow_left hL 3
      rw [hR₂, pow_succ]
      nlinarith
    calc (4 * R₂ + 2) * S.L ^ m₁ * S.L ≤ S.L ^ 4 * S.L ^ m₁ * S.L := by gcongr
      _ = S.L ^ (m₁ + 5) := by ring
  have hdiam : ∀ x ∈ Cubes.box x₀ fun _ ↦ q, ∀ y ∈ Cubes.box x₀ fun _ ↦ q,
      dinf x y ≤ 104 * (M * S.L ^ n) := fun x hx y hy ↦
    (dinf_le_iff.2 (Cubes.near_iff.1 (Cubes.near_of_mem_box (fun _ ↦ le_rfl) hx hy))).trans
      ((Nat.sub_le _ _).trans hq')
  obtain ⟨j, hnj, hjk, hΩ, hdisj, hsub⟩ := D.exists_index_siteNbhd hL hn
    (Nat.mul_le_mul hR hMe) hr hdiam (hΛ.trans inter_subset_right)
  set w := S.L ^ m₁ * S.L ^ j with hw
  have hwodd : Odd w := (S.odd_L.pow).mul S.odd_L.pow
  have hwpos : 0 < w := hwodd.pos
  obtain ⟨B, hcube, hcells, hside, hin, hnear⟩ := CoverGridBox.exists_cube_of_corner hwodd
    (fun i ↦ ((x₀ i).val : ℤ)) hq (m := 2 * R₂) (by omega)
  set T := (D.reblock m₁ hme).toSeqDom with hT
  have hsize : S.size = SequenceAverages.N0 T := (D.reblock m₁ hme).size_eq_N0
  -- the neighbourhood of `□̂` lies in `W` and in the layers of `j - 1` and `j`
  have hregion : ∀ margin ≤ 2 * R₂ * w + w,
      ∀ x ∈ minimalOrbitCoverBox (SequenceAverages.a0 T) B w margin,
        minimalOrbitCoverProjection T x ∈ (T.Ω (j - 1) \ T.Ω (j + 1)) ∩ S.toTorus W := by
    intro margin hmargin x hx
    have hfine : ∀ y ∈ B.fineSites w margin,
        ofs 0 y ∈ siteNbhd (Cubes.box x₀ fun _ ↦ q) ((4 * R₂ + 1) * w) := by
      intro y hy
      obtain ⟨z, hz, hyz⟩ := hnear margin y hy
      refine mem_siteNbhd.2 ⟨_, ofs_mem_box hz, (dinf_ofs_le hyz).trans ?_⟩
      nlinarith
    have hle : (4 * R₂ + 1) * w + 1 ≤ (4 * R₂ + 2) * S.L ^ m₁ * S.L ^ j := by
      rw [mul_assoc _ (S.L ^ m₁), ← hw]
      nlinarith
    have hmono := siteNbhd_mono (subset_refl (Cubes.box x₀ fun _ ↦ q)) hle
    have hmono' := (siteNbhd_mono (subset_refl (Cubes.box x₀ fun _ ↦ q))
      (Nat.le_succ ((4 * R₂ + 1) * w))).trans hmono
    obtain ⟨y, hy, hxy⟩ := B.exists_mem_fineSites_abs_sub_le (eta_pos S.L_pos) hwodd hx
    refine ⟨⟨S.coe_mem_toTorus_of_abs_sub_le (hΩ (hmono' (hfine y hy))) hxy, fun hx' ↦ ?_⟩,
      S.coe_mem_toTorus_of_abs_sub_le ?_ hxy⟩
    · obtain ⟨x', hx', hxn⟩ := S.exists_mem_siteNbhd_of_mem_coverBox hwodd hfine hx hx'
      exact disjoint_left.1 hdisj (hmono (siteNbhd_siteNbhd_subset _ _ _ hxn)) hx'
    · rcases mem_union.1 (hsub (hmono' (hfine y hy))) with h | h
      · exact (mem_inter.1 (hΛ h)).1
      · exact hW h
  -- the numbers of the cover clauses
  have hLr₃ : (0 : ℝ) < S.L ^ 3 := by positivity
  have hM₁r : (0 : ℝ) < (S.L : ℝ) ^ m₁ := by positivity
  have hR₂r : (0 : ℝ) < R₂ := by exact_mod_cast (by omega : 0 < R₂)
  have hsj := S.spacing_pos j
  set aV := cBox / (2 * R₂ * S.L ^ m₁ * S.L ^ 3) with haV
  have hreg := ((supportedRegularField_toSupported_iff (D := D.reblock m₁ hme) hG α U hα).2 hU).2
  rw [SupportField.supportedConfigValue_toSupported, ← (D.reblock m₁ hme).ef_preimage_toTorus]
    at hreg
  -- `□̂` has a side of at most `105 M a_j`
  have hM₂ : 2 * R₂ * S.L ^ m₁ ≤ M := by
    refine le_trans ?_ hr
    refine (Nat.mul_le_mul_right _ (by omega : 2 * R₂ ≤ 4 * R₂ + 2)).trans ?_
    exact Nat.le_mul_of_pos_right _ S.L_pos
  have hcellsM : B.cells 0 * S.L ^ m₁ ≤ 105 * M := by
    have hLj : 0 < S.L ^ j := pow_pos S.L_pos j
    have h₁ : 104 * (M * S.L ^ n) ≤ 104 * (M * S.L ^ j) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.L_pos hnj))
    have h₂ : 2 * R₂ * w ≤ M * S.L ^ j := by
      rw [hw, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hM₂
    have h₃ : 2 * w ≤ 2 * R₂ * w := Nat.mul_le_mul_right _ (by omega)
    refine Nat.le_of_mul_le_mul_right ?_ hLj
    calc B.cells 0 * S.L ^ m₁ * S.L ^ j = B.cells 0 * w := by rw [hw, mul_assoc]
      _ ≤ max (q + 2 * w) (2 * R₂ * w) := hside
      _ ≤ 105 * M * S.L ^ j := max_le (by linarith) (by linarith)
  have hcellsR : (B.cells 0 : ℝ) * (S.L ^ m₁ : ℕ) ≤ 105 * M := by exact_mod_cast hcellsM
  have hM₂r : 2 * ((S.L ^ m₁ : ℕ) : ℝ) ≤ M := by
    exact_mod_cast (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2 * R₂)).trans hM₂
  have hsp : sp T.L T.k j = S.spacing j := (D.reblock m₁ hme).sp_toSeqDom j
  have ha0 : SequenceAverages.a0 T = S.spacing 0 := (D.reblock m₁ hme).a0_toSeqDom
  have haV' : 2 * aV * R₂ * (S.L ^ m₁ : ℕ) = cBox / S.L ^ 3 := by
    rw [haV]
    push_cast
    field_simp
  -- the condition on the size of `□̂`
  have hsize₂ : (B.cells 0 * (S.L ^ m₁ : ℕ) * S.spacing j +
      2 * (S.L ^ m₁ : ℕ) * S.spacing j) * α ≤ 2 * aV * R₂ * (S.L ^ m₁ : ℕ) * S.spacing j := by
    have h₁ : 106 * (M * α) ≤ cBox / S.L ^ 3 := by
      rw [le_div_iff₀ hLr₃]
      rw [le_div_iff₀ (by positivity)] at hαc
      linarith
    rw [haV']
    calc _ = (B.cells 0 * (S.L ^ m₁ : ℕ) + 2 * (S.L ^ m₁ : ℕ)) * α * S.spacing j := by ring
      _ ≤ 106 * M * α * S.spacing j := by
          gcongr
          linarith
      _ ≤ _ := by
          rw [mul_assoc 106]
          gcongr
  obtain ⟨u, A, ⟨hu, hA, hUA, hbd⟩, hH⟩ := (hcov T rfl rfl R₂ le_rfl (S.toTorus W)
    ((U.extend 1).toConfig.cast hsize) α 1 (2 * BBox * S.L ^ 3) aV hα zero_le_one (by rw [mul_one])
    (by rw [haV]; push_cast; field_simp; rfl)
    (fun i x _ _ ↦ by
      rw [← Site.cast_cast_symm hsize x, Config.cast_apply_cast]
      exact ((U.extend 1) i _).2) (by rwa [one_mul]) j hjk B hcube
    (by
      rw [hsp]
      have : (2 * R₂ : ℝ) ≤ B.cells 0 := by exact_mod_cast hcells
      gcongr)
    (by
      rw [hsp]
      refine le_trans ?_ hsize₂
      gcongr
      exact le_add_of_nonneg_right (by positivity))
    (hregion _ (Nat.le_add_right _ _))).2 hM₁ (by rw [hsp]; exact hsize₂) (hregion _ le_rfl)
  rw [hsp, mul_div_cancel_right₀ _ hsj.ne'] at hbd hH
  refine ⟨j, B.fineSites w 0, u, A, _, hnj, ?_, hin, ⟨hu, hA, fun i z hz hz' ↦ ?_, ha0 ▸ hbd⟩,
    fun β hβ hβ₁ i ν x z hx hz hd ↦ ?_⟩
  · calc (B.cells 0 : ℝ) * (S.L ^ m₁ : ℕ) * (2 * BBox * S.L ^ 3) * α
        ≤ 105 * M * (2 * BBox * S.L ^ 3) * α := by gcongr
      _ = 105 * (2 * BBox * S.L ^ 3) * (M * α) := by ring
  · have := hUA i z hz hz'
    rw [reduceCover_eq_cast_ofs hsize, Config.cast_apply_cast, ha0] at this
    exact this
  · have h₁ := hH β hβ hβ₁ i ν x z hx hz
    have h₂ : S.spacing j = (S.L : ℝ) ^ j * S.spacing 0 := by
      rw [← div_eq_iff (S.spacing_pos 0).ne', S.spacing_div_spacing]
      simp
    simp only [ha0, hsp] at h₁
    have h₀ := S.spacing_pos 0
    have h₃ : ∀ s : ℝ, S.spacing 0 * s / S.spacing j = s / S.L ^ j := fun s ↦ by
      rw [h₂]
      field_simp
    rw [h₃] at h₁
    refine h₁ ?_
    rw [h₂, mul_comm]
    gcongr

/-- **The gauge of a regular configuration on a box** (Core, `lem:box-gauge`, for a configuration in
`𝔘(α)`; see the implementation notes).  There are `m₀`, `c > 0`, `B ≥ 0` and `B'(β) ≥ B` for
`0 < β < 1`, which depend on `G` and `L` only, with the following property.  Let `D` be a sequence
of domains with a block size `L^e ≥ M ≥ L^{m₀}` and a separation of at least `27`, and `W` a set
which contains `Ω₁`.  Let `□` be a cube of side `q ≤ 104 M L^n` in units of `a₀`, smaller than the
torus by at least `L^n`, such that every site within the distance `M a_n` of `□` lies in `W` and in
`Ω_n`.  Then every `U ∈ 𝔘_W(α)` with `M α ≤ c` has a gauge `v` on `□` with `U^v = e^{ia₀A}`, where
`a_n‖A‖`, `a_n‖A‖ + a_n²‖∇A‖` and `a_n³‖D*D A‖` are at most `B M α` (`eq:box-gauge`), and
`(v, A)` is a frame with the constant `B'(β) M α` for every `β` (`eq:box-gauge-holder`).

This is in substance `lem:local-reference`(ii), more general in the index of the layers near `□` and
with the bound of `D*D A`; the Core has the bounds of `U` on the neighbourhood `N` of a domain `Y'`
in the place of a set `W ⊇ Ω₁`. -/
theorem exists_boxGauge_of_mem_regularFields (hG : G.LieInput) {L : ℕ} (hL : 5 ≤ L) :
    ∃ (m₀ : ℕ) (c B : ℝ) (B' : ℝ → ℝ), 0 < c ∧ 0 ≤ B ∧ (∀ β, B ≤ B' β) ∧
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        (D : DomainSeq S e he R) {M : ℕ}, L ^ m₀ ≤ M → M ≤ S.L ^ e → 27 ≤ R →
      ∀ {n : ℕ}, n ≤ S.k → ∀ {x₀ : Site S.size} {q : ℕ}, 0 < q → q ≤ 104 * (M * S.L ^ n) →
      q + S.L ^ n ≤ S.size → ∀ {W : Finset (Site S.size)}, D.Ω 1 ⊆ W →
      siteNbhd (Cubes.box x₀ fun _ ↦ q) (M * S.L ^ n) ⊆ W ∩ D.Ω n →
      ∀ {α : ℝ}, 0 ≤ α → M * α ≤ c → ∀ {U : SupportField G W}, U ∈ regularFields D W hG α →
      ∃ (v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N S.size),
        IsSmallBoxGauge S G n (B * (M * α)) (fun β ↦ B' β * (M * α)) (Cubes.box x₀ fun _ ↦ q)
          (U.extend 1).toConfig v A := by
  obtain ⟨m₀, c, B, hc, hB, H⟩ := exists_isCoverGauge_of_mem_regularFields (G := G) hG hL
  refine ⟨m₀, c, 2 * B, fun β ↦ max 2 (InteriorSchauder.CI β) * B, hc, by positivity,
    fun β ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) hB, ?_⟩
  intro S hSL e he R _ D M hM hMe hR n hn x₀ q hq hq' hqS W hW hΛ α hα hαc U hU
  obtain ⟨j, P, u, A, K, hnj, hKB, hP, h, hH⟩ := H hSL D hM hMe hR hn hq hq' hW hΛ hα hαc hU
  have hqm : q < S.size := by have := pow_pos S.L_pos n; omega
  have hx₀ : (fun i ↦ ((x₀ i).val : ℤ)) ∈ P := hP _ fun i ↦ by constructor <;> simp [hq]
  have hK := h.K_nonneg hx₀
  have hKB₂ : 2 * K ≤ 2 * B * (M * α) := by linarith
  refine ⟨fun x ↦ u (cubeLift x₀ x), fun μ x ↦ A μ (cubeLift x₀ x), fun b hb ↦ ?_,
    fun x hx ↦ (h.unitNorm_le hnj hP hqm hx).trans hKB₂,
    fun b hb ↦ (h.norm_Ds2_D1_le hnj hP hqm hb).trans (by linarith), fun β hβ hβ₁ ↦ ?_⟩
  · exact (h.norm_le hnj (hP _ (cubeLift_mem (mem_bondsIn.1 hb).1)) b.1).trans (by linarith)
  · have hC : InteriorSchauder.CI β * K ≤ max 2 (InteriorSchauder.CI β) * K :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hK
    have h₂ : max 2 (InteriorSchauder.CI β) * K ≤
        max 2 (InteriorSchauder.CI β) * B * (M * α) := by
      rw [mul_assoc]
      gcongr
    refine h.isBoxFrame hnj hP hqS hβ.le (K' := max 2 (InteriorSchauder.CI β) * K)
      (fun i ν x z hx hz hd ↦ (hH β hβ hβ₁ i ν x z hx hz hd).trans ?_)
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) hK).trans h₂) (by positivity) h₂
    gcongr

/-- **The gauge of a minimal configuration on a box** (Core, `lem:box-gauge`; see the
implementation notes for the constants).  There are `m₀`, `c > 0`, `B ≥ 0` and `B'(β) ≥ B`, which
depend on `G` and `L` only, with the following property.  Let `D` be a sequence of domains with a
block size `L^e ≥ M ≥ L^{m₀}` and a separation of at least `27`, with a support `W` (the torus is
`DomainSeq.Support.univ`), for which `thm:minimiser` holds with the numbers `K`; let `U₀` be a
minimal configuration for data regular with `ε₁ ≤ a^v₁`, where `M B₃ε₁ ≤ c`; and let `□` be a cube
of side `q ≤ 104 M L^n` in units of `a₀`, smaller than the torus by at least `L^n`, such that every
site within the distance `M a_n` of `□` lies in the support and in `Ω_n`.  Then `U₀` has a gauge on
`□` with the constants `B M B₃ε₁` of `eq:box-gauge` and `B'(β) M B₃ε₁` of `eq:box-gauge-holder`. -/
theorem exists_boxGauge_of_isMinimal (hG : G.LieInput) {L : ℕ} (hL : 5 ≤ L) :
    ∃ (m₀ : ℕ) (c B : ℝ) (B' : ℝ → ℝ), 0 < c ∧ 0 ≤ B ∧ (∀ β, B ≤ B' β) ∧
      ∀ {r : ℝ} {hr : G.IsLogRadius r} {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R},
      K.Fits D → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {M : ℕ},
      L ^ m₀ ≤ M → M ≤ S.L ^ e → 27 ≤ R →
      ∀ {n : ℕ}, n ≤ S.k → ∀ {x₀ : Site S.size} {q : ℕ}, 0 < q → q ≤ 104 * (M * S.L ^ n) →
      q + S.L ^ n ≤ S.size →
      siteNbhd (Cubes.box x₀ fun _ ↦ q) (M * S.L ^ n) ⊆ W.sites ∩ D.Ω n →
      ∀ {ε₁ : ℝ}, 0 ≤ ε₁ → ε₁ ≤ K.a₁v → M * (K.B₃ * ε₁) ≤ c →
      ∀ {V : Data G S}, IsRegularData hr D W.sites V ε₁ →
      ∀ {U₀ : SupportField G W.sites}, IsMinimal hr D W.sites hG K.a₀v V U₀ →
      ∃ (v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N S.size),
        IsSmallBoxGauge S G n (B * (M * (K.B₃ * ε₁))) (fun β ↦ B' β * (M * (K.B₃ * ε₁)))
          (Cubes.box x₀ fun _ ↦ q) (U₀.extend 1).toConfig v A := by
  obtain ⟨m₀, c, B, B', hc, hB, hB', H⟩ := exists_boxGauge_of_mem_regularFields (G := G) hG hL
  refine ⟨m₀, c, B, B', hc, hB, hB', ?_⟩
  intro r hr K hK S e he R _ D hD heM₁ W M hM hMe hR n hn x₀ q hq hq' hqS hΛ ε₁ hε hεa hεc V hV
    U₀ hU₀
  exact H hD.L_eq D hM hMe hR hn hq hq' hqS W.Ω_one_subset hΛ
    (mul_nonneg K.B₃_pos.le hε) hεc ((hK.minimalOrbit hD W).mem_regularFields_of_isMinimal hε hεa
      hV hU₀)

end CoreLean.WilsonLoop
