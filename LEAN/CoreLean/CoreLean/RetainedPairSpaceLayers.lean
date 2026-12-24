module

public import CoreLean.RetainedPairSpace

@[expose] public section

/-!
# Localised sequences and the spaces of pairs of several scales

`def:localised-sequence` and `def:pair-space-layers` of BALABAN_CORE.tex (`caba3218c234`, lines 7472–7503), for
the sequence of domains `S` itself, whose block size `M = L^{m_M}` satisfies `M ≥ M_c` and whose separation
satisfies `R ≥ 27`.

* `localisedDomain`: the domain `Ω_n ∩ Ω_n(X)` of `eq:localised-sequence`, for `1 ≤ n ≤ p`. It is formed as the
  union of the cubes of `π^{M_c}_n` contained in both `Ω_n` and `Ω_n(X)`, which are unions of such cubes. As sets
  of points of the torus the two readings differ only by lower-dimensional pieces of the boundaries of the cubes,
  which contain no point of `T^{(0)}`. Hence the two readings have the same sites, bonds and plaquettes. The
  pointwise intersection of two unions of closed cubes is not a union of cubes in general, while the definition of
  a sequence of domains asks for one.
* `localisedSeq`: the localised sequence as a `SeqDom` with the block size `M_c` and the separation `27`
  (`def:localised-sequence`). The separation is the manuscript's remark: a point of `Ω_{n+1} ∩ Ω_{n+1}(X)` is
  farther than `27M_ca_n` from the complements of `Ω_n` and of `Ω_n(X)`. A point outside the union of the common
  cubes is a limit of points of one of the two complements (`setDist_le_of_not_cell`). `localisedDetSet` is
  `𝐁_p(X; {Ω_n})`, and `localised_support_collar` says that `X` is a support of the localised sequence.
* **`def:pair-space-layers`** (`pairSpaceLayers`): the sets `𝔘̃^c_j(X; α̃₀, α̃₁)`, with `c_{j,n}` (`layerFactor`)
  and `X_n` (`layerPart`) of `eq:layer-factor`, the conditions (i)–(iii), and the cubes of the class of the
  sequence (`def:regular-pairs`(i)) as cubes of the covering space with images in the torus.

Readings. The supremum norms "restricted to `X_n`" are taken, as in `def:norms`(i), over the components
attached at the sites of `X_n`: the plaquettes, interior bonds, bonds and gradient components of `X` whose base
site lies in `X_n`. The Hölder numbers are taken over the pairs of sites of `X_n` which enter `‖·‖^{(n)}_{β,X}`.
The case of the sequence of a label (the part of `X` in the support of the label, `def:label`) concerns a later
section and is the same definition with `X` replaced by that part.
-/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational
  RetainedGauge
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable (S : SeqDom)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

/-! ### The localised sequence -/

/-- The domains `Ω_n ∩ Ω_n(X)` of `eq:localised-sequence`: `𝕋` for `n = 0`, the union of the cubes of
`π^{M_c}_n` common to `Ω_n` and `Ω_n(X)` for `1 ≤ n ≤ p`, and `∅` for `n > p`. -/
def localisedDomain (m₁ mc p : ℕ) (X : Set Torus) (n : ℕ) : Set Torus :=
  if n = 0 then univ else if n ≤ p then
    cubesOf S (gridSide S (S.L ^ mc) n)
      (gridCentres S (gridSide S (S.L ^ mc) n) (S.Ω n) ∩
        gridCentres S (gridSide S (S.L ^ mc) n) (minimalDomain S m₁ mc X n))
  else ∅

/-- A union of cubes of a grid has no interior point of a grid cube outside it: if `x` lies in a cube not
contained in `Y`, then `x` is a limit of points outside `Y`, so that `dist(Yᶜ, B) ≤ dist(x, y)` for `y ∈ B`. -/
theorem setDist_le_of_not_cell {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    {Y B : Set Torus} (hY : IsCubeUnion S s Y) {c x y : Torus} (hc : c ∈ Lat (ellT S.L S.mT) s)
    (hcY : ¬ cell s c ⊆ Y) (hx : x ∈ cell s c) (hy : y ∈ B) :
    Yᶜ.Nonempty ∧ setDist Yᶜ B ≤ dist x y := by
  obtain ⟨C, hC, rfl⟩ := hY
  have hcC : c ∉ C := fun h => hcY (subset_biUnion_of_mem (u := fun c => cell s c) h)
  have hw : ∀ ν, ∃ w : ℝ, ((w : ℝ) : AddCircle (ellT S.L S.mT)) = (x - c) ν ∧ |w| ≤ s / 2 := by
    intro ν
    obtain ⟨w, hw, hwn⟩ := exists_rep ((x - c) ν)
    exact ⟨w, hw.symm, hwn ▸ (coord_le _ ν).trans (mem_cell.1 hx)⟩
  choose w hw hws using hw
  let q : ℝ → Torus := fun t => c + fun ν => (((1 - t) * w ν : ℝ) : AddCircle (ellT S.L S.mT))
  have hqc (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) : ‖q t - c‖ < s / 2 := by
    simp only [q, add_sub_cancel_left]
    rw [pi_norm_lt_iff (by positivity)]
    intro ν
    refine (norm_coe_le _).trans_lt ?_
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)]
    have := hws ν
    have := abs_nonneg (w ν)
    nlinarith
  have hqY (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) : q t ∉ cubesOf S s C := by
    intro hmem
    obtain ⟨c', hc', hqc'⟩ := mem_iUnion₂.1 hmem
    have hne : c' ≠ c := fun h => hcC (h ▸ hc')
    have h1 := cells_inter hs hM hp (hC hc') hc hne hqc' (mem_cell.2 (hqc t ht0 ht1).le)
    linarith [h1.2, hqc t ht0 ht1]
  have hqx (t : ℝ) (ht0 : 0 ≤ t) : dist (q t) x ≤ t * (s / 2) := by
    rw [dist_eq_norm]
    have e : q t - x = fun ν => ((-(t * w ν) : ℝ) : AddCircle (ellT S.L S.mT)) := by
      funext ν
      have h1 : (q t - x) ν = (((1 - t) * w ν : ℝ) : AddCircle (ellT S.L S.mT)) - (x - c) ν := by
        simp only [q, Pi.sub_apply, Pi.add_apply]
        abel
      rw [h1, ← hw ν, ← AddCircle.coe_sub]
      congr 1
      ring
    rw [e]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => (norm_coe_le _).trans ?_
    rw [abs_neg, abs_mul, abs_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left (hws ν) ht0
  refine ⟨⟨q 1, hqY 1 one_pos le_rfl⟩, le_of_forall_pos_le_add fun ε hε => ?_⟩
  set t := min 1 (ε / s) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hts : t * (s / 2) ≤ ε := by
    have h1 : t ≤ ε / s := min_le_right _ _
    have h2 : t * (s / 2) ≤ ε / s * (s / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : ε / s * (s / 2) = ε / 2 := by field_simp
    linarith
  have h1 := setDist_le (show q t ∈ (cubesOf S s C)ᶜ from hqY t ht0 ht1) hy
  have h2 := dist_triangle (q t) x y
  linarith [hqx t ht0.le]

/-- `Ω_n(X)` is a union of cubes of `π^{M_c}_n`. -/
theorem minimalDomain_isCubeUnion (m₁ mc : ℕ) (X : Set Torus) {n : ℕ} (hn : 1 ≤ n) :
    IsCubeUnion S (gridSide S (S.L ^ mc) n) (minimalDomain S m₁ mc X n) :=
  let ⟨C, hC, h⟩ := minimalDomain_cubes S m₁ mc X hn
  ⟨C, hC, h⟩

/-- `Ω_n` is a union of cubes of `π^{M_c}_n` for `M_c ≤ M`. -/
theorem seq_isCubeUnion {mc : ℕ} (hmc : mc ≤ S.mM) {n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ S.k) :
    IsCubeUnion S (gridSide S (S.L ^ mc) n) (S.Ω n) := by
  obtain ⟨C, hC, hΩ⟩ := S.cubes n hn1 hnk
  obtain ⟨H, hH⟩ := (S.L_odd.pow : Odd (S.L ^ (S.mM - mc)))
  refine isCubeUnion_refine S (gridSide_pos S mc n)
    (by have := S.Lpos; positivity : 0 < 2 * S.L ^ (S.mT + S.k - (mc + n)))
    (ellT_eq_gridSide S (by have := S.mM_le; omega)) (H := H) ?_ ⟨C, hC, hΩ⟩
  have e : (2 * H + 1 : ℕ) = S.L ^ (S.mM - mc) := by omega
  rw [e]
  unfold gridSide
  push_cast
  rw [show S.mM = mc + (S.mM - mc) by omega, pow_add]
  simp only [Nat.add_sub_cancel_left]
  ring

/-- The cubes of `π^{M_c}_{n+1}` in a union of cubes of `π^{M_c}_n` are covered by the cubes of `π^{M_c}_n`
contained in it. -/
theorem cell_succ_subset {mc n : ℕ} (hnk : mc + (n + 1) ≤ S.mT + S.k) {c : Torus}
    (hc : c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ mc) (n + 1))) {Y Y' : Set Torus}
    (hY : cell (gridSide S (S.L ^ mc) (n + 1)) c ⊆ Y) (hY' : cell (gridSide S (S.L ^ mc) (n + 1)) c ⊆ Y') :
    cell (gridSide S (S.L ^ mc) (n + 1)) c ⊆
      cubesOf S (gridSide S (S.L ^ mc) n)
        (gridCentres S (gridSide S (S.L ^ mc) n) Y ∩ gridCentres S (gridSide S (S.L ^ mc) n) Y') := by
  obtain ⟨H, hH⟩ := S.L_odd
  have hss : gridSide S (S.L ^ mc) (n + 1) = (2 * H + 1 : ℕ) * gridSide S (S.L ^ mc) n := by
    rw [show (2 * H + 1 : ℕ) = S.L by omega]
    unfold gridSide sp
    push_cast
    ring
  have hcell := cell_eq_biUnion (gridSide_pos S mc n)
    (by have := S.Lpos; positivity : 0 < 2 * S.L ^ (S.mT + S.k - (mc + n)))
    (ellT_eq_gridSide S (by omega)) hss hc
  intro z hz
  have hz' := hz
  rw [hcell] at hz'
  simp only [mem_iUnion, exists_prop, mem_inter_iff] at hz'
  obtain ⟨x, ⟨hx, hxc⟩, hzx⟩ := hz'
  have hsub : cell (gridSide S (S.L ^ mc) n) x ⊆ cell (gridSide S (S.L ^ mc) (n + 1)) c := by
    rw [hcell]
    exact subset_biUnion_of_mem (u := fun x => cell (gridSide S (S.L ^ mc) n) x) ⟨hx, hxc⟩
  exact mem_iUnion₂.2 ⟨x, ⟨⟨hx, hsub.trans hY⟩, ⟨hx, hsub.trans hY'⟩⟩, hzx⟩

/-- **The sequence localised to `X`, of the order `p`** (`eq:localised-sequence`), a sequence of domains with the
block size `M_c` and the separation `27`. -/
def localisedSeq (m₁ mc p : ℕ) (X : Set Torus) (hp : p ≤ S.k) (hmc : mc ≤ S.mM) (hR : 27 ≤ S.R) : SeqDom where
  L := S.L
  L_odd := S.L_odd
  three_le_L := S.three_le_L
  k := S.k
  mT := S.mT
  one_le_mT := S.one_le_mT
  mM := mc
  mM_le := hmc.trans S.mM_le
  R := 27
  one_le_R := by norm_num
  Ω := localisedDomain S m₁ mc p X
  Ω_zero := by simp [localisedDomain]
  Ω_succ := by
    intro n
    by_cases h : n + 1 ≤ p
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [localisedDomain]
      · unfold localisedDomain
        rw [if_neg (by omega : n + 1 ≠ 0), if_pos h, if_neg (by omega : n ≠ 0), if_pos (by omega : n ≤ p)]
        refine iUnion₂_subset fun c hc => ?_
        refine cell_succ_subset S (by have := S.mM_le; omega) hc.1.1 ?_ ?_
        · exact hc.1.2.trans (S.Ω_succ n)
        · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          exact hc.2.2.trans (minimalDomain_succ_subset S m₁ mc X (n' + 1))
    · simp only [localisedDomain, (by omega : n + 1 ≠ 0), h, if_false]
      exact empty_subset _
  Ω_top := by
    intro n hn
    unfold localisedDomain
    rw [if_neg (by omega : n ≠ 0), if_neg (by omega : ¬ n ≤ p)]
  cubes := by
    intro n hn1 _
    by_cases h : n ≤ p
    · unfold localisedDomain
      rw [if_neg (by omega : n ≠ 0), if_pos h]
      exact ⟨gridCentres S (gridSide S (S.L ^ mc) n) (S.Ω n) ∩
        gridCentres S (gridSide S (S.L ^ mc) n) (minimalDomain S m₁ mc X n), fun c hc => hc.1.1, rfl⟩
    · unfold localisedDomain
      rw [if_neg (by omega : n ≠ 0), if_neg h]
      exact ⟨∅, empty_subset _, by simp⟩
  sep := by
    intro n hn1 hnk hcomp hne
    have hn : n + 1 ≤ p := by
      by_contra h
      simp only [localisedDomain, (by omega : n + 1 ≠ 0), h, if_false] at hne
      exact hne.ne_empty rfl
    unfold localisedDomain at hcomp hne ⊢
    rw [if_neg (by omega : n + 1 ≠ 0), if_pos hn] at hne ⊢
    rw [if_neg (by omega : n ≠ 0), if_pos (by omega : n ≤ p)] at hcomp ⊢
    change ((27 * S.L ^ mc : ℕ) : ℝ) * sp S.L S.k n < _
    have e : ((27 * S.L ^ mc : ℕ) : ℝ) * sp S.L S.k n = 27 * gridSide S (S.L ^ mc) n := by
      unfold gridSide; push_cast; ring
    rw [e]
    set s := gridSide S (S.L ^ mc) n with hs_def
    have hs := gridSide_pos S mc n
    have hM : 0 < 2 * S.L ^ (S.mT + S.k - (mc + n)) := by have := S.Lpos; positivity
    have hp' : ellT S.L S.mT = ((2 * S.L ^ (S.mT + S.k - (mc + n)) : ℕ) : ℝ) * s :=
      ellT_eq_gridSide S (by have := S.mM_le; omega)
    obtain ⟨y₀, hy₀⟩ := hne
    -- the two separations
    have hRM : 27 * s ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by
      have h1 : (27 : ℝ) ≤ S.R := by exact_mod_cast hR
      have h2 : ((S.L ^ mc : ℕ) : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right S.Lpos hmc
      have h3 := Lattices.sp_pos (k := S.k) S.Lpos n
      rw [hs_def]
      unfold gridSide
      push_cast at h2 ⊢
      have h4 : (0 : ℝ) ≤ (S.L : ℝ) ^ mc := by positivity
      have h5 : (0 : ℝ) ≤ S.R := by linarith
      calc 27 * ((S.L : ℝ) ^ mc * sp S.L S.k n) ≤ S.R * ((S.L : ℝ) ^ mc * sp S.L S.k n) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg h4 h3.le)
        _ ≤ S.R * ((S.L : ℝ) ^ S.mM * sp S.L S.k n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3.le) h5
        _ = S.R * (S.L : ℝ) ^ S.mM * sp S.L S.k n := by ring
    have hmin : ∀ {i : ℕ}, i ≤ p →
        (minimalSeq S m₁ mc X p hp (hmc.trans S.mM_le)).Ω i = minimalDomain S m₁ mc X i :=
      fun hi => minimalSeq_Ω (S := S) (m₁ := m₁) (X := X) hp (hmc.trans S.mM_le) hi
    -- every point of the new domain lies in both domains
    have hy_mem (y : Torus) (hy : y ∈ cubesOf S (gridSide S (S.L ^ mc) (n + 1))
        (gridCentres S (gridSide S (S.L ^ mc) (n + 1)) (S.Ω (n + 1)) ∩
          gridCentres S (gridSide S (S.L ^ mc) (n + 1)) (minimalDomain S m₁ mc X (n + 1)))) :
        y ∈ S.Ω (n + 1) ∧ y ∈ minimalDomain S m₁ mc X (n + 1) := by
      obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
      exact ⟨hc.1.2 hyc, hc.2.2 hyc⟩
    -- the separations of the two sequences, `+∞` replaced by `27M_ca_n + 1` for an empty complement
    have hd₁ : (S.Ω n)ᶜ.Nonempty → 27 * s < setDist (S.Ω n)ᶜ (S.Ω (n + 1)) := fun h =>
      hRM.trans_lt (S.sep n hn1 hnk h ⟨y₀, (hy_mem y₀ hy₀).1⟩)
    have hd₂ : (minimalDomain S m₁ mc X n)ᶜ.Nonempty →
        27 * s < setDist (minimalDomain S m₁ mc X n)ᶜ (minimalDomain S m₁ mc X (n + 1)) := by
      intro h
      have hsep := (minimalSeq S m₁ mc X p hp (hmc.trans S.mM_le)).sep n hn1 hnk
      rw [hmin (by omega : n ≤ p), hmin hn] at hsep
      have h' := hsep h ⟨y₀, (hy_mem y₀ hy₀).2⟩
      change ((27 * S.L ^ mc : ℕ) : ℝ) * sp S.L S.k n < _ at h'
      rwa [e] at h'
    classical
    let d₁ : ℝ := if (S.Ω n)ᶜ.Nonempty then setDist (S.Ω n)ᶜ (S.Ω (n + 1)) else 27 * s + 1
    let d₂ : ℝ := if (minimalDomain S m₁ mc X n)ᶜ.Nonempty then
      setDist (minimalDomain S m₁ mc X n)ᶜ (minimalDomain S m₁ mc X (n + 1)) else 27 * s + 1
    have hd₁' : 27 * s < d₁ := by
      by_cases h : (S.Ω n)ᶜ.Nonempty
      · simp only [d₁, h, if_true]; exact hd₁ h
      · simp only [d₁, h, if_false]; linarith
    have hd₂' : 27 * s < d₂ := by
      by_cases h : (minimalDomain S m₁ mc X n)ᶜ.Nonempty
      · simp only [d₂, h, if_true]; exact hd₂ h
      · simp only [d₂, h, if_false]; linarith
    -- the lower bound for each pair of points
    have hpair (x : Torus) (hx : x ∉ cubesOf S s (gridCentres S s (S.Ω n) ∩
          gridCentres S s (minimalDomain S m₁ mc X n))) (y : Torus)
        (hy : y ∈ cubesOf S (gridSide S (S.L ^ mc) (n + 1))
          (gridCentres S (gridSide S (S.L ^ mc) (n + 1)) (S.Ω (n + 1)) ∩
            gridCentres S (gridSide S (S.L ^ mc) (n + 1)) (minimalDomain S m₁ mc X (n + 1)))) :
        min d₁ d₂ ≤ dist x y := by
      obtain ⟨c, hc, hxc⟩ := cells_cover hs x
      have hcc : ¬ (cell s c ⊆ S.Ω n ∧ cell s c ⊆ minimalDomain S m₁ mc X n) := fun h =>
        hx (mem_iUnion₂.2 ⟨c, ⟨⟨hc, h.1⟩, ⟨hc, h.2⟩⟩, hxc⟩)
      rcases not_and_or.1 hcc with h | h
      · obtain ⟨hne, hle⟩ := setDist_le_of_not_cell S hs hM hp' (seq_isCubeUnion S hmc hn1 hnk.le) hc h hxc
          (hy_mem y hy).1
        refine (min_le_left _ _).trans ?_
        simp only [d₁, hne, if_true]
        exact hle
      · obtain ⟨hne, hle⟩ := setDist_le_of_not_cell S hs hM hp' (minimalDomain_isCubeUnion S m₁ mc X hn1) hc h
          hxc (hy_mem y hy).2
        refine (min_le_right _ _).trans ?_
        simp only [d₂, hne, if_true]
        exact hle
    obtain ⟨x₀, hx₀⟩ := hcomp
    exact (lt_min hd₁' hd₂').trans_le (le_csInf ⟨_, x₀, hx₀, y₀, hy₀, rfl⟩ (by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact hpair x hx y hy))

/-- **The determining set `𝐁_p(X; {Ω_n})`** of the localised sequence. -/
def localisedDetSet (m₁ mc p : ℕ) (X : Set Torus) (hp : p ≤ S.k) (hmc : mc ≤ S.mM) (hR : 27 ≤ S.R) :
    Set (ℕ × Torus) :=
  (localisedSeq S m₁ mc p X hp hmc hR).detSet

theorem localisedSeq_mM {m₁ mc p : ℕ} {X : Set Torus} (hp : p ≤ S.k) (hmc : mc ≤ S.mM) (hR : 27 ≤ S.R) :
    (localisedSeq S m₁ mc p X hp hmc hR).mM = mc := rfl

theorem localisedSeq_R {m₁ mc p : ℕ} {X : Set Torus} (hp : p ≤ S.k) (hmc : mc ≤ S.mM) (hR : 27 ≤ S.R) :
    (localisedSeq S m₁ mc p X hp hmc hR).R = 27 := rfl

/-- **`X` is a support of its localised sequences**: given `M_c ≥ LR₂M₁`, every point within `R₂M₁a₁` of
`Ω₁ ∩ Ω₁(X)` lies in `X`. -/
theorem localised_support_collar {m₁ mc j p : ℕ} (hj : 1 ≤ j) (hjk : mc + j ≤ S.mT + S.k) (hp : p ≤ S.k)
    (hmc : mc ≤ S.mM) (hR : 27 ≤ S.R) {X : Set Torus} (hX : IsCubeUnion S (gridSide S (S.L ^ mc) j) X)
    {R₂ : ℕ} (hMc : S.L * R₂ * S.L ^ m₁ ≤ S.L ^ mc) :
    RetainedSupportWideCollar (localisedSeq S m₁ mc p X hp hmc hR) m₁ R₂ X := by
  intro x hx y hy
  change y ∈ localisedDomain S m₁ mc p X 1 at hy
  have hp1 : 1 ≤ p := by
    by_contra h
    simp only [localisedDomain, one_ne_zero, (by omega : ¬ 1 ≤ p), if_false] at hy
    exact hy
  simp only [localisedDomain, one_ne_zero, hp1, if_true, if_false] at hy
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
  have hy' : y ∈ minimalFirst S m₁ mc X := hc.2.2 hyc
  have hd := minimalFirst_dist S hj hjk hX hx hy'
  change (R₂ : ℝ) * (S.L : ℝ) ^ m₁ * sp S.L S.k 1 < dist x y
  refine lt_of_lt_of_le ?_ hd
  unfold gridSide
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos 1
  have hlt : R₂ * S.L ^ m₁ < S.L ^ mc := by
    rcases Nat.eq_zero_or_pos (R₂ * S.L ^ m₁) with h0 | hpos
    · rw [h0]; exact pow_pos S.Lpos _
    · have h3 := S.three_le_L
      calc R₂ * S.L ^ m₁ < S.L * (R₂ * S.L ^ m₁) := by nlinarith
        _ = S.L * R₂ * S.L ^ m₁ := by ring
        _ ≤ S.L ^ mc := hMc
  have hlt' : (R₂ : ℝ) * (S.L : ℝ) ^ m₁ < ((S.L ^ mc : ℕ) : ℝ) := by exact_mod_cast hlt
  exact mul_lt_mul_of_pos_right hlt' hsp

/-! ### The space of pairs of several scales -/

/-- `c_{j,n} = 1 - β(1 - 2^{-(j-n)})` (`eq:layer-factor`). -/
def layerFactor (β : ℝ) (j n : ℕ) : ℝ := 1 - β * (1 - (2⁻¹ : ℝ) ^ (j - n))

/-- `X_n = X ∩ (Ω_n \ Ω_{n+1})` for `n < j` and `X_j = X ∩ Ω_j` (`eq:layer-factor`). -/
def layerPart (j : ℕ) (X : Set Torus) (n : ℕ) : Set Torus :=
  if n < j then X ∩ (S.Ω n \ S.Ω (n + 1)) else X ∩ S.Ω j

/-- The cubes of the condition (ii) of `def:pair-space-layers`, as cubes of the covering space with `10 ≤` cells
of `π_n` per side `≤ 20`: for `n < j` a cube of the class of the sequence of index `n` (`def:regular-pairs`(i)),
contained in `Ω_n \ Ω_{n+2}` and meeting `Ω_n \ Ω_{n+1}`; for `n = j` a cube contained in `Ω_j`. -/
def LayerCube (j n : ℕ) (B : CoverGridBox) : Prop :=
  (∀ μ, B.cells μ = B.cells 0) ∧ 10 ≤ B.cells 0 ∧ B.cells 0 ≤ 20 ∧
    if n < j then
      (∀ z ∈ minimalOrbitCoverBox (a0 S) B (boxWidth S n) 0,
        minimalOrbitCoverProjection S z ∈ S.Ω n \ S.Ω (n + 2)) ∧
      ∃ z ∈ minimalOrbitCoverBox (a0 S) B (boxWidth S n) 0,
        minimalOrbitCoverProjection S z ∈ S.Ω n \ S.Ω (n + 1)
    else ∀ z ∈ minimalOrbitCoverBox (a0 S) B (boxWidth S n) 0, minimalOrbitCoverProjection S z ∈ S.Ω j

/-- The fine sites of a covering box whose images lie in `X` (the sites of `□ ∩ X`). -/
def boxSitesIn (n : ℕ) (B : CoverGridBox) (X : Set Torus) : Set CoverSite :=
  {x | x ∈ B.fineSites (boxWidth S n) 0 ∧ S.ef (reduceCover (SequenceAverages.N0 S) x) ∈ X}

/-- The gauge of the condition (ii) on `□ ∩ X`, with the site set `P`: `U^v = e^{ia₀A}` on the bonds of `P`,
`a_n‖A‖_∞ ≤ K` there, and `a_n²‖∇_{id}A‖_∞ ≤ K` at the components whose cells lie in `P`. -/
def BoxGaugeOn (U : Cfg) (n : ℕ) (P : Set CoverSite) (K : ℝ) : Prop :=
  ∃ (v : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat),
    (∀ x ∈ P, v x ∈ G.carrier) ∧
    (∀ μ x, x ∈ P → x + coverUnit μ ∈ P →
      v x * U μ (reduceCover (SequenceAverages.N0 S) x) * (v (x + coverUnit μ))⁻¹ =
        expU (Complex.I • ((a0 S : ℂ) • A μ x))) ∧
    (∀ μ x, x ∈ P → x + coverUnit μ ∈ P → sp S.L S.k n * ‖A μ x‖ ≤ K) ∧
    (∀ μ ν x, x ∈ P → x + coverUnit μ ∈ P → x + coverUnit ν ∈ P → x + coverUnit μ + coverUnit ν ∈ P →
      sp S.L S.k n ^ 2 * ‖((a0 S : ℂ))⁻¹ • (A ν (x + coverUnit μ) - A ν x)‖ ≤ K)

variable {S} {hG : G.LieInput}

/-- **The conditions of `def:pair-space-layers`** for a pair `q` on the bonds of `X` with the representative
`𝐔 = e^{ia₀A'}U` and the forms `K`, `ψ`, `p` of its second entry, for `n ∈ [j]_0`. -/
structure PairSpaceLayersRep (Q : PairSetting hG S) (j : ℕ) (X : Set Torus) (α₀ α₁ : ℕ → ℝ) (β : ℝ)
    (q : PairOn (N := N) S X) (U : SupportedConfig S (fineSet S X) N) (A' : XBonds S X → Mat)
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S))
    (p : Form1 N (SequenceAverages.N0 S)) : Prop where
  second_mem : ∀ b, q.2 b ∈ G.lieC
  rep : ∀ b, q.1 b = expU ((Complex.I * aC S) • A' b) * U b
  real_mem : ∀ b, U b ∈ G.carrier
  form_mem : ∀ b, A' b ∈ G.lieC
  K_mem : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K μ ν x ∈ G.lieC
  /-- `K` is a `2`-form. -/
  K_skew : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K ν μ x = -K μ ν x
  ψ_mem : ∀ x ∈ fineSet S X, ψ x ∈ G.lieC
  p_mem : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → p μ x ∈ G.lieC
  /-- `𝐉 = D^*_UK + D_Uψ + p` on the interior bonds of `X`. -/
  div_eq : ∀ μ x, IsInteriorBond S (fineSet S X) μ x →
    formValue S X q.2 μ x = Ds2 (aC S) (supportedConfigValue S (fineSet S X) U) K μ x +
      D0 (aC S) (supportedConfigValue S (fineSet S X) U) ψ μ x + p μ x
  /-- (i) The plaquettes of `X_n` (`eq:pair-space-layers`). -/
  plaq : ∀ n ≤ j, ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (layerPart S j X n)) μ ν x →
    hs ((plaq (supportedConfigValue S (fineSet S X) U) μ ν x : Mat) - 1) ≤
        layerFactor β j n * α₀ n * (a0 S / sp S.L S.k n) ^ 2 ∧
      hs ((plaq (pairConfig S q) μ ν x : Mat) - 1) ≤ layerFactor β j n * α₀ n * (a0 S / sp S.L S.k n) ^ 2
  /-- (i) `a_n²‖K‖_{∞,X_n} ≤ c_{j,n}α_{0,n}`. -/
  K_sup : ∀ n ≤ j, sp S.L S.k n ^ 2 * supOn (fun r : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
      r.1 ≠ r.2.1 ∧ PlaqIn (fineSet S X) r.1 r.2.1 r.2.2 ∧ r.2.2 ∈ fineSet S (layerPart S j X n))
      (fun r => ‖K r.1 r.2.1 r.2.2‖) ≤ layerFactor β j n * α₀ n
  /-- (i) `a_n²‖K‖^{(n)}_{β_d}` over the pairs of sites of `X_n`. -/
  K_holder : ∀ n ≤ j, sp S.L S.k n ^ 2 * holderNormOn S.L n (supportedConfigValue S (fineSet S X) U) Q.βd
      (fun r : Fin 4 × Fin 4 => K r.1 r.2) (fun r x x' => r.1 ≠ r.2 ∧
        pairBox S (squareOffsets r.1 r.2) (squareOffsets_nonempty _ _) x x' ⊆ X ∧
        x ∈ fineSet S (layerPart S j X n) ∧ x' ∈ fineSet S (layerPart S j X n)) ≤ layerFactor β j n * α₀ n
  /-- (i) `a_n²‖ψ‖_{∞,X_n} ≤ c_{j,n}α_{0,n}`. -/
  ψ_sup : ∀ n ≤ j, sp S.L S.k n ^ 2 * supOn (fun x : Site (SequenceAverages.N0 S) =>
      x ∈ fineSet S (layerPart S j X n)) (fun x => ‖ψ x‖) ≤ layerFactor β j n * α₀ n
  /-- (i) `a_n²‖ψ‖^{(n)}_{β_d}` over the pairs of sites of `X_n`. -/
  ψ_holder : ∀ n ≤ j, sp S.L S.k n ^ 2 * holderNormOn S.L n (supportedConfigValue S (fineSet S X) U) Q.βd
      (fun _ : Unit => ψ) (fun _ x x' => pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X ∧
        x ∈ fineSet S (layerPart S j X n) ∧ x' ∈ fineSet S (layerPart S j X n)) ≤ layerFactor β j n * α₀ n
  /-- (i) `a_n³‖p‖_{∞,X_n} ≤ c_{j,n}α_{0,n}` on the interior bonds of `X`. -/
  p_sup : ∀ n ≤ j, sp S.L S.k n ^ 3 * supOn (fun r : Fin 4 × Site (SequenceAverages.N0 S) =>
      IsInteriorBond S (fineSet S X) r.1 r.2 ∧ r.2 ∈ fineSet S (layerPart S j X n))
      (fun r => ‖p r.1 r.2‖) ≤ layerFactor β j n * α₀ n
  /-- (ii) The gauges on the cubes. -/
  boxes : ∀ n ≤ j, ∀ B : CoverGridBox, LayerCube S j n B →
    BoxGaugeOn (G := G) S (supportedConfigValue S (fineSet S X) U) n (boxSitesIn S n B X)
      (boxSide S n B / sp S.L S.k n * Q.Br * α₀ n)
  /-- (iii) `a_n‖A'‖_∞ ≤ c_{j,n}α_{1,n}` on `X_n`. -/
  form_sup : ∀ n ≤ j, sp S.L S.k n * supOn (fun r : Fin 4 × Site (SequenceAverages.N0 S) =>
      r.2 ∈ bondsOf (fineSet S X) r.1 ∧ r.2 ∈ fineSet S (layerPart S j X n))
      (fun r => ‖formValue S X A' r.1 r.2‖) ≤ layerFactor β j n * α₁ n
  /-- (iii) `a_n²‖∇_UA'‖_∞ ≤ c_{j,n}α_{1,n}` on `X_n`. -/
  form_grad : ∀ n ≤ j, sp S.L S.k n ^ 2 * supOn (fun r : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
      PlaqIn (fineSet S X) r.1 r.2.1 r.2.2 ∧ r.2.2 ∈ fineSet S (layerPart S j X n))
      (fun r => ‖Transports.gradU (aC S) (supportedConfigValue S (fineSet S X) U) (formValue S X A')
        (r.1, r.2.1) r.2.2‖) ≤ layerFactor β j n * α₁ n

/-- **`𝔘̃^c_j(X; α̃₀, α̃₁)`** (`def:pair-space-layers`), for the sequence `S`, with `0 < β < 1` in `c_{j,n}` and the
exponent `β_d` and the number `B_r` of the setting. -/
def pairSpaceLayers (Q : PairSetting hG S) (j : ℕ) (X : Set Torus) (α₀ α₁ : ℕ → ℝ) (β : ℝ) :
    Set (PairOn (N := N) S X) :=
  {q | ∃ U A' K ψ p, PairSpaceLayersRep Q j X α₀ α₁ β q U A' K ψ p}

end RetainedSmallField
end CoreLean
