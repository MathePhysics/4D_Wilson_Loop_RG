module

public import CoreLean.WilsonLoop.Core.ChainPairSource
public import CoreLean.WilsonLoop.Core.SurfaceForms

/-!
# The parts of the source of the third field with the function `θ`

Core `lem:cut-source-size` bounds the source of the third field, which in the frame of the pair of
the second configuration is (`Label.AreSmallOld.pairSource_cutEntry_apply`)
`𝔧' = θ²J' + θ(1 - θ)𝕁'₂ + (1 - θ)Q^Tθ₁μ`, with the current `J'` of `𝖢'₂`.  This file gives the
forms of the first two parts and their sizes in the units of the old sequence (the proof of the
lemma, "The three parts").

The configuration `𝖢'₂` is `e^{ia₀𝔞}V` near the surface of `𝒲₂`, with a gauge field `V` which is
trivial off `𝒲₂` and a form `𝔞` which vanishes next to `𝒲₂` (`IsSurfaceMove`).  The first part has
the forms of `J'` over `V`, cut off by `θ²`, and the second part those of `𝕁'₂`, cut off by
`θ(1 - θ)`.

## Main definitions

* `Label.surfaceSites`: the sites of a domain within `9M_c a_h` of `𝒲₂`.
* `SecondEntryForms.surfaceSource`: the forms of the first two parts.

## Main statements

* `Label.AreSmallOld.pow_mul_norm_current_le`: the supposition (a) at the bonds of a site next to
  `𝒲₂`, in the unit of the site.
* `Label.AreSmallOld.isFormOf_surfaceSource`: they are forms of the first two parts.
* `Label.AreSmallOld.isOfUnitSizeOn_surfaceSource`: their five numbers are at most
  `17(1029Nr + L³α) + 9γ_c`.
* `Label.IsChainCut.surfaceSource_eq_zero`: they vanish beyond `7M_c a_h` of `𝒲₂`.

## Implementation notes

* **The differences of `θ`.**  The Core supposes `a_h‖∂θ‖_∞ ≤ 1`.  Here this is the bound
  `|θ(x) - θ(z)| ≤ |x - z|₁/L^h`, which follows along the paths.
* **The unit next to `𝒲₂`.**  A bond with an end in `𝒲₂` may join two layers.  The supposition (a)
  then gives the bound in the finer unit, which costs a factor `L³`.

## References

* Core `lem:cut-source-size`, `def:chain-fields`, `eq:local-divergence-size`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticeKappa

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The two products of the cut-off function -/

/-- The increments of `θ²`, for a function with values in `[0, 1]`. -/
theorem abs_sq_sub_sq_le_of_mem_Icc {s t δ : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (h : |s - t| ≤ δ) : |s ^ 2 - t ^ 2| ≤ 2 * δ := by
  have h₁ : |s + t| ≤ 2 := abs_le.2 ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul h₁ h (abs_nonneg _) zero_le_two

/-- The increments of `θ(1 - θ)`, for a function with values in `[0, 1]`. -/
theorem abs_mul_one_sub_sub_le_of_mem_Icc {s t δ : ℝ} (hs : s ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Icc 0 1) (h : |s - t| ≤ δ) : |s * (1 - s) - t * (1 - t)| ≤ δ := by
  have h₁ : |1 - s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.2, ht.2], by linarith [hs.1, ht.1]⟩
  have e : s * (1 - s) - t * (1 - t) = (1 - s - t) * (s - t) := by ring
  rw [e, abs_mul]
  exact (mul_le_mul h₁ h (abs_nonneg _) zero_le_one).trans_eq (one_mul δ)

/-- **The forms of the first two parts of the source** (Core, the proof of `lem:cut-source-size`,
"The three parts"), over the gauge field `V`: those of the current of `e^{ia₀𝔞}V` cut off by `θ²`,
and forms `F` of the second entry `𝕁'₂` cut off by `θ(1 - θ)`. -/
def SecondEntryForms.surfaceSource [NeZero N] {S : Scales} (hG : G.LieInput)
    (θ : Site S.size → ℝ) (V : Config N S.size) (A : Form1 N S.size)
    (F : SecondEntryForms N S.size) : SecondEntryForms N S.size :=
  (SecondEntryForms.ofSurfaceMove hG V A).cutoff (S.spacing 0 : ℂ) V (fun x ↦ θ x ^ 2) +
    F.cutoff (S.spacing 0 : ℂ) V fun x ↦ θ x * (1 - θ x)

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}

variable (ℓ P 𝒳 Y) in
/-- **The sites of a domain near the surface** (Core `lem:cut-source-size`(b)): the sites of the
cubes of `Y` within `9M_c a_h` of `𝒲₂`. -/
def surfaceSites (eMc : ℕ) : Finset (Site C.size) :=
  (C.pi n ℓ.ord_le).unionSites Y ∩
    siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ eMc * C.L ^ P.oldOrder n))

namespace AreSmallOld

variable {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}

/-! ### The sites near the surface -/

/-- **The unit of the old sequence near `𝒲₂` is at most `a_h`** (Core, the proof of
`lem:cut-source-size`): at a site `x` with a site within `9M_c a_h` of `𝒲₂` within its unit. -/
theorem sc_le_oldOrder (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {eMc : ℕ} (heMc : eMc + 2 ≤ C.eM)
    {x z : Site C.size} (hxz : d1 x z ≤ C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc x)
    (hz : z ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ eMc * C.L ^ P.oldOrder n))) :
    (h𝒳.chainOldSeq hL).toDomSeq.sc x ≤ P.oldOrder n := by
  by_contra! hlt
  set j := (h𝒳.chainOldSeq hL).toDomSeq.sc x
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hx : x ∈ ℓ.chainOldΩ P 𝒳 j := (mem_sdiff.1 ((h𝒳.chainOldSeq hL).mem_sdiff_sc x)).1
  obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
  have h₁ := h𝒳.distGE_chainNbhd_chainOldΩ_of_lt hL hlt w hw x hx
  rw [hi, Nat.add_sub_cancel] at h₁
  have h₂ : dinf w x ≤ C.L ^ (i + 1) + 9 * (C.L ^ eMc * C.L ^ i) := by
    rw [dinf_comm]
    refine (dinf_triangle x z w).trans (add_le_add ((dinf_le_d1 _ _).trans (hi ▸ hxz))
      (hzw.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos ?_)))))
    omega
  have h₃ : C.L ^ (i + 1) + 9 * (C.L ^ eMc * C.L ^ i) ≤ C.M * C.L ^ i := by
    have h₄ : C.L ^ eMc * C.L ^ 2 ≤ C.M := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right C.L_pos heMc
    have h₅ : 1 ≤ C.L ^ eMc := Nat.one_le_pow _ _ C.L_pos
    have h₆ : C.L + 9 * C.L ^ eMc ≤ C.M := by
      refine le_trans ?_ h₄
      have h₇ : C.L ≤ C.L ^ eMc * C.L := Nat.le_mul_of_pos_left _ h₅
      have h₈ : C.L ^ eMc ≤ C.L ^ eMc * C.L := Nat.le_mul_of_pos_right _ C.L_pos
      have h₉ : C.L ^ eMc * C.L ^ 2 = C.L * (C.L ^ eMc * C.L) := by ring
      have := Nat.mul_le_mul_right (C.L ^ eMc * C.L) hL
      omega
    calc _ = (C.L + 9 * C.L ^ eMc) * C.L ^ i := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h₆
  have h₄ : 0 < C.M * C.L ^ i := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  omega

/-- **The neighbourhood of a site of a domain near the surface** (Core, after `def:chain-fields`): a
domain which contains the components of `𝒳` with which it shares a cube contains the sites within
`M_c a_h` of its sites near `𝒲₂`. -/
theorem siteNbhd_subset_unionSites (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G)
    (hL : 28 ≤ C.L) (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {x : Site C.size}
    (hx : x ∈ ℓ.surfaceSites P 𝒳 Y 𝔟.eMc) :
    siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) ⊆ (C.pi n ℓ.ord_le).unionSites Y := by
  obtain ⟨hxY, hxW⟩ := mem_inter.1 hx
  obtain ⟨X, hX, hxX, hsub⟩ := h𝒳.exists_siteNbhd_subset_unionSites 𝔟 hL hxW
  exact hsub.trans (CubeGrid.unionSites_mono (hY X hX ⟨_, mem_inter.2
    ⟨CubeGrid.mem_unionSites.1 (componentInterior_subset X hxX), CubeGrid.mem_unionSites.1 hxY⟩⟩))

/-- `28a_h ≤ M_c a_h`. -/
theorem twentyEight_mul_pow_le (hL : 28 ≤ C.L) {eMc : ℕ} (he : 1 ≤ eMc) (h : ℕ) :
    28 * C.L ^ h ≤ C.L ^ eMc * C.L ^ h :=
  Nat.mul_le_mul_right _ (hL.trans (Nat.le_self_pow (by omega) C.L))

/-- **The sites where the cut-off source is formed**: a site `x` of the domain which has within its
unit a site within `6M_c a_h` of `𝒲₂` lies within `7M_c a_h` of `𝒲₂`, and the sites within `3a_h` of
it are sites of the domain near the surface. -/
theorem siteNbhd_subset_surfaceSites (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G)
    (hL : 28 ≤ C.L) (he : 1 ≤ 𝔟.eMc) (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {x z : Site C.size}
    (hxY : x ∈ (C.pi n ℓ.ord_le).unionSites Y)
    (hxz : d1 x z ≤ C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc x)
    (hz : z ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (6 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))) :
    siteNbhd {x} (3 * C.L ^ P.oldOrder n) ⊆ ℓ.surfaceSites P 𝒳 Y 𝔟.eMc := by
  have hj := h𝒳.sc_le_oldOrder hL 𝔟.eMc_add_two_le hxz (siteNbhd_mono subset_rfl (by omega) hz)
  have h₁ := hxz.trans (Nat.pow_le_pow_right C.L_pos hj)
  have h₂ := twentyEight_mul_pow_le hL he (P.oldOrder n)
  obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
  have hxw : dinf x w ≤ 7 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) :=
    (dinf_triangle x z w).trans ((add_le_add ((dinf_le_d1 _ _).trans h₁) hzw).trans (by omega))
  refine subset_inter ((siteNbhd_mono subset_rfl (by omega)).trans
    (h𝒳.siteNbhd_subset_unionSites 𝔟 hL hY (mem_inter.2 ⟨hxY, mem_siteNbhd.2
      ⟨w, hw, hxw.trans (by omega)⟩⟩))) fun y hy ↦ ?_
  obtain ⟨x', hx', hyx⟩ := mem_siteNbhd.1 hy
  obtain rfl := mem_singleton.1 hx'
  exact mem_siteNbhd.2 ⟨w, hw, (dinf_triangle _ _ _).trans ((add_le_add hyx hxw).trans (by omega))⟩

/-! ### The supposition (a) -/

/-- **The current next to `𝒲₂`, in the unit of a site** (Core `lem:cut-source-size`(a)).  Let `V` be
a configuration which on the bonds within `a₀` of a site `x` is equal to `V₀`, and let the current
of `V₀` be at most `α a_j⁻³` at the bonds of the domains `Ω_j` of the old sequence.  Then the
current of `V` at the bonds of `x` is at most `L³α a(x)⁻³`: the other end of such a bond may lie in
the next finer layer. -/
theorem pow_mul_norm_current_le {hG : G.LieInput} {V V₀ : Config N C.size} {α : ℝ} (hα : 0 ≤ α)
    {x : Site C.size} (hV₀ : ∀ j, ∀ b ∈ bondsIn (ℓ.chainOldΩ P 𝒳 j), b.2 = x →
      C.spacing j ^ 3 * ‖current (C.spacing 0 : ℂ) hG V₀ b.1 b.2‖ ≤ α)
    (hV : EqOnBondsIn (siteNbhd {x} 1) V V₀) (μ : Fin 4) :
    C.spacing ((h𝒳.chainOldSeq hL).toDomSeq.sc x) ^ 3 *
      ‖current (C.spacing 0 : ℂ) hG V μ x‖ ≤ (C.L : ℝ) ^ 3 * α := by
  set j := (h𝒳.chainOldSeq hL).toDomSeq.sc x
  have hx : x ∈ ℓ.chainOldΩ P 𝒳 j := (mem_sdiff.1 ((h𝒳.chainOldSeq hL).mem_sdiff_sc x)).1
  have hL1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  rw [current_congr_of_eqOnBondsIn _ hG hV
    (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ)]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · refine le_trans ?_ (le_mul_of_one_le_left hα (one_le_pow₀ hL1))
    rw [hj]
    exact hV₀ 0 (μ, x) (mem_bondsIn.2 (by simp [chainOldΩ_zero])) rfl
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hjk : j ≤ C.k := (h𝒳.chainOldSeq hL).toDomSeq.sc_le x
  have hb : (μ, x) ∈ bondsIn (ℓ.chainOldΩ P 𝒳 i) := by
    have hxi := h𝒳.chainOldΩ_succ_subset i (hi ▸ hx)
    refine mem_bondsIn.2 ⟨hxi, ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · simp [chainOldΩ_zero]
    by_contra hxμ
    have h₁ := h𝒳.distGE_chainOldΩ hL hi₀ (by omega) (x + unit _ μ) (mem_compl.2 hxμ) x (hi ▸ hx)
    have h₂ : dinf (x + unit _ μ) x ≤ 1 := by
      rw [dinf_comm]
      exact dinf_self_add_unit _ _
    have h₃ : 0 < 27 * C.L ^ C.eM * C.L ^ i :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos C.L_pos _)) (pow_pos C.L_pos _)
    omega
  have hs : C.spacing j = C.L * C.spacing i := by
    rw [hi, C.spacing_eq_pow_mul, C.spacing_eq_pow_mul i]
    ring
  rw [hs, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hV₀ i _ hb rfl) (by positivity)

/-! ### The first two parts -/

/-- **The sites where the second part is formed** (Core, the proof of `lem:cut-source-size`: "the
second part is supported at the distances between `5M_c a_h` and `8M_c a_h`"): as in
`siteNbhd_subset_surfaceSites`, for a site which is not within `5M_c a_h` of `𝒲₂`. -/
theorem siteNbhd_subset_chainOuterRegion (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G)
    (hL : 28 ≤ C.L) (he : 1 ≤ 𝔟.eMc) {x z : Site C.size}
    (hxz : d1 x z ≤ C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc x)
    (hz : z ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (6 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)))
    (hz' : z ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))) :
    siteNbhd {x} (3 * C.L ^ P.oldOrder n) ⊆ ℓ.chainOuterRegion P 𝒳 := fun y hy ↦
  mem_compl.2 fun hyW ↦ hz' (by
    have h₁ := hxz.trans (Nat.pow_le_pow_right C.L_pos
      (h𝒳.sc_le_oldOrder hL 𝔟.eMc_add_two_le hxz (siteNbhd_mono subset_rfl (by omega) hz)))
    have h₂ := twentyEight_mul_pow_le hL he (P.oldOrder n)
    obtain ⟨x', hx', hyx⟩ := mem_siteNbhd.1 hy
    obtain rfl := mem_singleton.1 hx'
    refine mem_siteNbhd.2 ⟨y, hyW, (dinf_triangle z x' y).trans ?_⟩
    rw [dinf_comm] at hyx
    have h₃ := (dinf_comm z x').trans_le ((dinf_le_d1 _ _).trans h₁)
    omega)

variable [NeZero N] {θ θ₁ : Site C.size → ℝ} {V : Config N C.size} {A J₂ : Form1 N C.size}
  {F : SecondEntryForms N C.size} {β r α γ : ℝ} {X : Finset (Site C.size)}

omit [NeZero N] in
/-- The support of `θ²`. -/
theorem _root_.CoreLean.WilsonLoop.Label.IsChainCut.mem_siteNbhd_of_sq_ne_zero {eMc : ℕ}
    (hθ : ℓ.IsChainCut P 𝒳 eMc θ θ₁) {z : Site C.size} (hz : θ z ^ 2 ≠ 0) :
    z ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (6 * (C.L ^ eMc * C.L ^ P.oldOrder n)) := by
  by_contra h
  exact hz (by rw [hθ.eq_zero z h]; norm_num)

omit [NeZero N] in
/-- The support of `θ(1 - θ)`. -/
theorem _root_.CoreLean.WilsonLoop.Label.IsChainCut.mem_and_notMem_of_mul_ne_zero {eMc : ℕ}
    (hθ : ℓ.IsChainCut P 𝒳 eMc θ θ₁) {z : Site C.size} (hz : θ z * (1 - θ z) ≠ 0) :
    z ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (6 * (C.L ^ eMc * C.L ^ P.oldOrder n)) ∧
      z ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ eMc * C.L ^ P.oldOrder n)) := by
  refine ⟨?_, fun h ↦ hz (by rw [hθ.eq_one z h]; norm_num)⟩
  by_contra h
  exact hz (by rw [hθ.eq_zero z h]; norm_num)

/-- **The first two parts of the source have the forms of `SecondEntryForms.surfaceSource`** (Core,
the proof of `lem:cut-source-size`, "The three parts"), on a set of sites of the domain. -/
theorem isFormOf_surfaceSource (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (hGc : G.carrier ≤ G.complexified) (he : 1 ≤ 𝔟.eMc) (hθ : ℓ.IsChainCut P 𝒳 𝔟.eMc θ θ₁)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y)
    (H : IsSurfaceMove G (ℓ.chainNbhd P 𝒳 2) (ℓ.surfaceSites P 𝒳 Y 𝔟.eMc) (P.oldOrder n) β r V A)
    (hF : F.IsFormOf G (C.spacing 0 : ℂ) V
      (ℓ.surfaceSites P 𝒳 Y 𝔟.eMc ∩ ℓ.chainOuterRegion P 𝒳) fun b ↦ J₂ b.1.1 b.1.2)
    (hX : X ⊆ (C.pi n ℓ.ord_le).unionSites Y) :
    (SecondEntryForms.surfaceSource 𝔟.hG θ V A F).IsFormOf G (C.spacing 0 : ℂ) V X fun b ↦
      (θ b.1.2 : ℂ) ^ 2 •
          current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) A V) b.1.1 b.1.2 +
        ((θ b.1.2 : ℂ) * (1 - θ b.1.2)) • J₂ b.1.1 b.1.2 := by
  have h2 : 2 ≤ 3 * C.L ^ P.oldOrder n := by
    have := Nat.one_le_pow (P.oldOrder n) _ C.L_pos
    omega
  have h₁ := (H.isFormOf_ofSurfaceMove (hG := 𝔟.hG) hGc subset_rfl).cutoff (X := X)
    (χ := fun x ↦ θ x ^ 2) (J := current (C.spacing 0 : ℂ) 𝔟.hG (expMul (C.spacing 0 : ℂ) A V))
    𝔟.hG (fun b _ ↦ hGc (H.isGField _ _)) fun x hx hθx ↦ (inter_subset_left.trans (siteNbhd_mono subset_rfl h2)).trans
      (h𝒳.siteNbhd_subset_surfaceSites 𝔟 hL he hY (hX hx) (by simp [Transports.d1_self])
        (hθ.mem_siteNbhd_of_sq_ne_zero hθx))
  have h₂ := hF.cutoff (X := X) (χ := fun x ↦ θ x * (1 - θ x)) 𝔟.hG
    (fun b _ ↦ hGc (H.isGField _ _)) fun x hx hθx ↦ (inter_subset_left.trans (siteNbhd_mono subset_rfl h2)).trans (by
      have hz := hθ.mem_and_notMem_of_mul_ne_zero hθx
      exact subset_inter (h𝒳.siteNbhd_subset_surfaceSites 𝔟 hL he hY (hX hx)
        (by simp [Transports.d1_self]) hz.1)
          (h𝒳.siteNbhd_subset_chainOuterRegion 𝔟 hL he (by simp [Transports.d1_self]) hz.1 hz.2))
  refine cast (congrArg _ (funext fun b ↦ ?_)) (h₁.add 𝔟.hG h₂)
  push_cast
  rfl

/-- **The five numbers of the first two parts** (Core, the proof of `lem:cut-source-size`, "The
three parts"), in the units of the old sequence: at most `17(1029Nr + L³α) + 9γ`, where

* (a) the current of the configuration `V₀`, which is `V` on the bonds of `𝒲₂` and `1` on the
  others, is at most `αa_j⁻³` at the bonds of the domain `Ω_j` which start in `X`;
* (b) `r` bounds the form `𝔞` near `𝒲₂` (`IsSurfaceMove`), and `r ≤ (48√N)⁻¹`;
* (c) the five numbers of the forms of `𝕁'₂` next to `𝒲₂` and outside of it are at most `γ`;

and the differences of `θ` are at most `a_h⁻¹`. -/
theorem isOfUnitSizeOn_surfaceSource (hGc : G.carrier ≤ G.complexified) (he : 1 ≤ 𝔟.eMc)
    (hθ : ℓ.IsChainCut P 𝒳 𝔟.eMc θ θ₁) (hθ₀ : ∀ x, θ x ∈ Set.Icc 0 1)
    (hθ' : ∀ x z, |θ x - θ z| ≤ (d1 x z : ℝ) / (C.L : ℝ) ^ P.oldOrder n)
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hr : 0 ≤ r)
    (hr' : r ≤ 1 / (48 * √N)) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (H : IsSurfaceMove G (ℓ.chainNbhd P 𝒳 2) (ℓ.surfaceSites P 𝒳 Y 𝔟.eMc) (P.oldOrder n) β r V A)
    {V₀ : Config N C.size} (hV₀ : EqOnBondsIn (ℓ.chainNbhd P 𝒳 2) V V₀)
    (hV₀' : ∀ b ∉ bondsIn (ℓ.chainNbhd P 𝒳 2), V₀ b.1 b.2 = 1)
    (hcur : ∀ j, ∀ b ∈ bondsIn (ℓ.chainOldΩ P 𝒳 j), b.2 ∈ X →
      C.spacing j ^ 3 * ‖current (C.spacing 0 : ℂ) 𝔟.hG V₀ b.1 b.2‖ ≤ α)
    (hF : F.IsOfUnitSizeOn (h𝒳.chainOldSeq hL) V
      (ℓ.surfaceSites P 𝒳 Y 𝔟.eMc ∩ ℓ.chainOuterRegion P 𝒳) β γ)
    (hX : X ⊆ (C.pi n ℓ.ord_le).unionSites Y) :
    (SecondEntryForms.surfaceSource 𝔟.hG θ V A F).IsOfUnitSizeOn (h𝒳.chainOldSeq hL) V X β
      (17 * (1029 * N * r + (C.L : ℝ) ^ 3 * α) + 9 * γ) := by
  have h3 : C.L ^ P.oldOrder n + 2 ≤ 3 * C.L ^ P.oldOrder n := by
    have := Nat.one_le_pow (P.oldOrder n) _ C.L_pos
    omega
  have hC : 0 ≤ 1029 * N * r + (C.L : ℝ) ^ 3 * α := by positivity
  intro x hx
  have hsc {z} (hd : d1 x z ≤ C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc x)
      (hz : z ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (6 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))) :=
    h𝒳.sc_le_oldOrder hL 𝔟.eMc_add_two_le hd (siteNbhd_mono subset_rfl (by omega) hz)
  have hnb {z} (hd : d1 x z ≤ C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc x)
      (hz : z ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (6 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))) :=
    h𝒳.siteNbhd_subset_surfaceSites 𝔟 hL he hY (hX hx) hd hz
  have hpow {z} (hd : d1 x z ≤ C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc x)
      (hz : z ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (6 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))) :
      C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc x + 2 ≤ 3 * C.L ^ P.oldOrder n :=
    (Nat.add_le_add_right (Nat.pow_le_pow_right C.L_pos (hsc hd hz)) 2).trans h3
  have h₁ := SecondEntryForms.IsOfSizeOn.cutoff (h := P.oldOrder n) (κ := 2) (X := X)
    (X₀ := ℓ.surfaceSites P 𝒳 Y 𝔟.eMc)
    (F := .ofSurfaceMove 𝔟.hG V A) (χ := fun x ↦ θ x ^ 2) (x := x)
    (j := (h𝒳.chainOldSeq hL).toDomSeq.sc x) hβ₀ hβ₁ hC zero_le_two H.isGField
    (fun z ↦ ⟨by positivity, pow_le_one₀ (hθ₀ z).1 (hθ₀ z).2⟩)
    (fun z z' ↦ abs_sq_sub_sq_le_of_mem_Icc (hθ₀ z) (hθ₀ z') (hθ' z z'))
    (fun z hz hd ↦ hsc hd (hθ.mem_siteNbhd_of_sq_ne_zero hz))
    (fun z hz hd ↦ (siteNbhd_mono subset_rfl (hpow hd (hθ.mem_siteNbhd_of_sq_ne_zero hz))).trans
      (hnb hd (hθ.mem_siteNbhd_of_sq_ne_zero hz)))
    fun z hz hd ↦ by
      have hz := hθ.mem_siteNbhd_of_sq_ne_zero hz
      refine H.isOfSizeOn hGc hβ₀ hr hr' (by positivity) (hsc hd hz)
        ((siteNbhd_mono subset_rfl (by omega)).trans (hnb hd hz)) fun _ μ ↦
        pow_mul_norm_current_le hα (fun j b hb hbx ↦ hcur j b hb (hbx ▸ hx)) (fun b hb ↦ ?_) μ
      by_cases hbW : b ∈ bondsIn (ℓ.chainNbhd P 𝒳 2)
      · exact hV₀ b hbW
      · rw [hV₀' b hbW, H.eq_one b hbW (hnb hd hz (siteNbhd_mono subset_rfl (by omega)
          (mem_bondsIn.1 hb).1))]
  have h₂ := SecondEntryForms.IsOfSizeOn.cutoff (h := P.oldOrder n) (κ := 1) (X := X)
    (X₀ := ℓ.surfaceSites P 𝒳 Y 𝔟.eMc ∩ ℓ.chainOuterRegion P 𝒳) (F := F)
    (χ := fun x ↦ θ x * (1 - θ x)) (x := x) (j := (h𝒳.chainOldSeq hL).toDomSeq.sc x) hβ₀ hβ₁ hγ
    zero_le_one H.isGField
    (fun z ↦ ⟨mul_nonneg (hθ₀ z).1 (sub_nonneg.2 (hθ₀ z).2), by
      nlinarith [(hθ₀ z).1, (hθ₀ z).2]⟩)
    (fun z z' ↦ (abs_mul_one_sub_sub_le_of_mem_Icc (hθ₀ z) (hθ₀ z') (hθ' z z')).trans_eq
      (one_mul _).symm)
    (fun z hz hd ↦ hsc hd (hθ.mem_and_notMem_of_mul_ne_zero hz).1)
    (fun z hz hd ↦ by
      have hz := hθ.mem_and_notMem_of_mul_ne_zero hz
      exact (siteNbhd_mono subset_rfl (hpow hd hz.1)).trans (subset_inter
        (hnb hd hz.1)
          (h𝒳.siteNbhd_subset_chainOuterRegion 𝔟 hL he hd hz.1 hz.2)))
    fun z hz hd ↦ hF x (by
      have hz := hθ.mem_and_notMem_of_mul_ne_zero hz
      exact mem_inter.2 ⟨hnb hd hz.1 (subset_siteNbhd _ _ (mem_singleton_self x)), h𝒳.siteNbhd_subset_chainOuterRegion 𝔟 hL he hd hz.1 hz.2
        (subset_siteNbhd _ _ (mem_singleton_self x))⟩)
  exact (h₁.add h₂).mono_const (le_of_eq (by ring))

/-- **The first two parts vanish beyond `7M_c a_h` of `𝒲₂`** (Core, the proof of
`lem:cut-source-size`, "The bound"). -/
theorem _root_.CoreLean.WilsonLoop.Label.IsChainCut.surfaceSource_eq_zero
    {hG : G.LieInput} {eMc : ℕ} (hθ : ℓ.IsChainCut P 𝒳 eMc θ θ₁) {x : Site C.size}
    (hx : x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2) (7 * (C.L ^ eMc * C.L ^ P.oldOrder n))) :
    (∀ μ ν, (SecondEntryForms.surfaceSource hG θ V A F).K μ ν x = 0) ∧
      (SecondEntryForms.surfaceSource hG θ V A F).ψ x = 0 ∧
        ∀ μ, (SecondEntryForms.surfaceSource hG θ V A F).p μ x = 0 := by
  have hz {z : Site C.size} (hd : dinf x z ≤ 1) : θ z = 0 := hθ.eq_zero z fun h ↦ hx (by
    obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 h
    have : 0 < C.L ^ eMc * C.L ^ P.oldOrder n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
    exact mem_siteNbhd.2 ⟨w, hw, (dinf_triangle x z w).trans (by omega)⟩)
  have h₀ : θ x = 0 := hz (by simp)
  have h₁ (μ : Fin 4) : θ (x + unit _ μ) = 0 := hz (dinf_self_add_unit _ _)
  have h₂ (μ : Fin 4) : θ (x - unit _ μ) = 0 := hz (by rw [dinf_comm]; exact dinf_sub_unit _ _)
  refine ⟨fun μ ν ↦ ?_, ?_, fun μ ↦ ?_⟩
  · simp [SecondEntryForms.surfaceSource, h₀]
  · simp [SecondEntryForms.surfaceSource, h₀]
  · rw [SecondEntryForms.surfaceSource, SecondEntryForms.add_p, Pi.add_apply, Pi.add_apply,
      SecondEntryForms.cutoff_p_eq_zero (by simp [h₀]) (by simp [h₁]) (fun ν _ ↦ by simp [h₂]),
      SecondEntryForms.cutoff_p_eq_zero (by simp [h₀]) (by simp [h₁]) (fun ν _ ↦ by simp [h₂]),
      add_zero]

end AreSmallOld

end Label

end CoreLean.WilsonLoop
