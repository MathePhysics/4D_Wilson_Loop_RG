module

public import CoreLean.WilsonLoop.Core.ChainHypotheses
public import CoreLean.WilsonLoop.Core.CutTrivialField

/-!
# The configuration `U_{1,2}` next to the surface `∂𝒲₂` (`eq:cut-trivial`)

The member `U_{1,2}` of the chain is the minimiser of the cut sequence, whose domains are fine next
to the surface `∂𝒲₂`, for the data `𝖵^c`, which are `1` in `𝒲₃ \ 𝒲₁`.  In this set `U_{1,2}` is a
gauge transform of a field `e^{ia₀H}`, and within half the width of `𝒲₃ \ 𝒲₂` of the surface the
form `H` is small in the unit `a_h` of the old order `h` (`P.oldOrder n`).

## Main definitions

* `Label.chainWidth`: the width `M R_{h+1} a_{h+1}` of `𝒲₃ \ 𝒲₂` and of `𝒲₂ \ 𝒲₁`.
* `Label.chainCollar`: the set `𝒲₃ \ 𝒲₁`.
* `Label.chainStrip`: the sites within a distance `d` of the surface.

## Main statements

* `Label.AreSmallOld.chainCollar_subset_chainOldΩ`,
  `Label.AreSmallOld.disjoint_chainCollar_chainOldΩ`: `𝒲₃ \ 𝒲₁` lies in the layer `h` of the old
  sequence.
* `Label.mem_chainCutΩ_of_notMem_chainStrip`: beyond `ρ_h` of the surface the cut sequence has the
  domains of the old one.
* `Label.AreSmallOld.chainCutData_eq_one`: `𝖵^c = 1` on the bonds of the layers in it.
* `Label.exists_eq_spacingMove_one_of_data_eq_one`: a minimal configuration of any sequence with the
  block size `M_c` is small in the unit `a_h` where its data are trivial.
* `Label.AreSmallOld.exists_chainCutMember_eq_spacingMove_one`: `eq:cut-trivial`.

## Implementation notes

* The Core treats `Y_+ = 𝒲₃ \ 𝒲₂` and `Y_- = 𝒲₂ \ 𝒲₁` one after the other, compares there with the
  members `U_1` and `U_2`, and joins the two forms, which vanish near the surface.  We localise the
  cut sequence to the union `𝒲₃ \ 𝒲₁`, so that one form serves both sides.  That the form vanishes
  on the bonds with no end in `Ω^c₁`, and the gauge transformation is `1` there, is stated as well.
* The bound holds within half the width of the surface; the set `K` of the Core has a quarter.
* The constant `a` of the regularity of `𝖵^c` is a variable; the Core has `a = 2 a_⋆`.

## References

* Core: `prop:chain-regular`, `eq:cut-trivial`, `eq:chain-regions`, `lem:chain-sequences`,
  `def:chain-members`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))

/-- **The width `M R_{h+1} a_{h+1}`** of the sets `𝒲₃ \ 𝒲₂` and `𝒲₂ \ 𝒲₁`, in units of `a₀` (Core,
`eq:chain-regions`; `h` is the old order `P.oldOrder n`). -/
def chainWidth (C : CubeSystem) (n : ℕ) (P : OperationParams) : ℕ :=
  C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)

/-- **The set `𝒲₃ \ 𝒲₁`**, the union of `Y_+ = 𝒲₃ \ 𝒲₂` and `Y_- = 𝒲₂ \ 𝒲₁` (Core, the proof of
`prop:chain-regular`, "The configuration `U_{1,2}` next to the surface"). -/
def chainCollar : Finset (Site C.size) := ℓ.chainNbhd P 𝒳 3 \ ℓ.chainNbhd P 𝒳 1

/-- **The sites within the distance `d` of the surface `∂𝒲₂`**, that is of a site of `𝒲₂` and of a
site outside it. -/
def chainStrip (d : ℕ) : Finset (Site C.size) :=
  siteNbhd (ℓ.chainNbhd P 𝒳 2) d ∩ siteNbhd (ℓ.chainNbhd P 𝒳 2)ᶜ d

variable {ℓ P 𝒳}

theorem mem_chainCollar {x : Site C.size} :
    x ∈ ℓ.chainCollar P 𝒳 ↔ x ∈ ℓ.chainNbhd P 𝒳 3 ∧ x ∉ ℓ.chainNbhd P 𝒳 1 :=
  mem_sdiff

theorem mem_chainStrip {d : ℕ} {x : Site C.size} :
    x ∈ ℓ.chainStrip P 𝒳 d ↔ (∃ y ∈ ℓ.chainNbhd P 𝒳 2, dinf x y ≤ d) ∧
      ∃ z ∉ ℓ.chainNbhd P 𝒳 2, dinf x z ≤ d := by
  simp [chainStrip]

/-- A site next to one within `d` of the surface is within `d + r` of it. -/
theorem mem_chainStrip_of_dinf_le {d r : ℕ} {x y : Site C.size} (hx : x ∈ ℓ.chainStrip P 𝒳 d)
    (h : dinf y x ≤ r) : y ∈ ℓ.chainStrip P 𝒳 (r + d) := by
  obtain ⟨⟨p, hp, hxp⟩, q, hq, hxq⟩ := mem_chainStrip.1 hx
  exact mem_chainStrip.2 ⟨⟨p, hp, (dinf_triangle y x p).trans (add_le_add h hxp)⟩,
    q, hq, (dinf_triangle y x q).trans (add_le_add h hxq)⟩

/-- **The width is large against the block size `M_c`** (Core, the proof of `prop:chain-regular`,
`M R_{h+1} a_{h+1} ≥ L³ M_c a_h`), for `M ≥ L² M_c`. -/
theorem pow_three_mul_le_chainWidth {eMc : ℕ} (heMc : eMc + 2 ≤ C.eM) :
    C.L ^ 3 * (C.L ^ eMc * C.L ^ P.oldOrder n) ≤ chainWidth C n P := by
  have hR : 1 ≤ C.R (P.oldOrder n + 1) := Nat.one_le_pow _ _ C.L_pos
  have hM : C.L ^ eMc * C.L ^ 2 ≤ C.M := by
    rw [← pow_add]; exact Nat.pow_le_pow_right C.L_pos heMc
  calc C.L ^ 3 * (C.L ^ eMc * C.L ^ P.oldOrder n)
      = C.L ^ eMc * C.L ^ 2 * 1 * C.L ^ (P.oldOrder n + 1) := by ring
    _ ≤ _ := by unfold chainWidth; gcongr

/-- **The width is large against the depths of the minimal sequences**: half of it exceeds
`ρ_h = 2 (27 + L) M_c a_{h-1}` (`Scales.minimalDepthBound`) by the width `10 M_c a_h` and more. -/
theorem minimalDepthBound_add_le_half_chainWidth {eMc : ℕ} (hL : 28 ≤ C.L)
    (heMc : eMc + 2 ≤ C.eM) :
    C.minimalDepthBound eMc (P.oldOrder n) + 10 * (C.L ^ eMc * C.L ^ P.oldOrder n) ≤
      chainWidth C n P / 2 := by
  set p := C.L ^ eMc * C.L ^ P.oldOrder n
  have hw : C.L ^ 3 * p ≤ chainWidth C n P := pow_three_mul_le_chainWidth heMc
  have hρ : C.minimalDepthBound eMc (P.oldOrder n) ≤ 4 * C.L * p := by
    have hh : C.L ^ (P.oldOrder n - 1) ≤ C.L ^ P.oldOrder n :=
      Nat.pow_le_pow_right C.L_pos (Nat.sub_le _ _)
    calc C.minimalDepthBound eMc (P.oldOrder n)
        = 2 * (27 + C.L) * C.L ^ eMc * C.L ^ (P.oldOrder n - 1) := rfl
      _ ≤ 4 * C.L * C.L ^ eMc * C.L ^ P.oldOrder n :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hh
      _ = _ := mul_assoc _ _ _
  have hL3 : 2 * (4 * C.L + 10) ≤ C.L ^ 3 := by nlinarith [Nat.mul_le_mul hL hL]
  have := Nat.mul_le_mul_right p hL3
  rw [Nat.le_div_iff_mul_le two_pos]
  linarith

/-- **The old and the cut sequence have the same domains beyond `ρ_h` of the surface** (Core,
`lem:chain-sequences`(ii)): the inclusion which is not `chainCutΩ_subset_chainOldΩ`. -/
theorem mem_chainCutΩ_of_notMem_chainStrip {eMc M₁ : ℕ} (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc ≤ C.eM)
    {j : ℕ} {x : Site C.size} (hx : x ∈ ℓ.chainOldΩ P 𝒳 j) {d : ℕ}
    (hd : C.minimalDepthBound eMc (P.oldOrder n) ≤ d) (hxd : x ∉ ℓ.chainStrip P 𝒳 d) :
    x ∈ ℓ.chainCutΩ P 𝒳 eMc M₁ j := by
  rcases le_or_gt j (P.oldOrder n) with hj | hj
  swap
  · rwa [chainCutΩ_of_gt hj]
  refine mem_chainCutΩ_of_distGE hM₁ heMc hj hx ?_
  rw [mem_chainStrip, not_and_or] at hxd
  push Not at hxd
  refine hxd.imp (fun h ↦ distGE_singleton_right_iff.2 fun z hz ↦ ?_)
    fun h ↦ distGE_singleton_right_iff.2 fun z hz ↦ ?_
  · have := h z hz
    rw [dinf_comm] at this
    omega
  · have := h z (mem_compl.1 hz)
    rw [dinf_comm] at this
    omega

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P 𝒳)
include h𝒳

/-- **The width separates `𝒲_q` from the complement of `𝒲_{q+1}`** (Core, `eq:chain-regions`). -/
theorem chainWidth_lt_dinf {q : ℕ} {x y : Site C.size} (hx : x ∈ ℓ.chainNbhd P 𝒳 q)
    (hy : y ∉ ℓ.chainNbhd P 𝒳 (q + 1)) : chainWidth C n P < dinf x y := by
  obtain ⟨X, hX, hxX⟩ := mem_chainNbhd.1 hx
  have hpos : 0 < chainWidth C n P :=
    Nat.mul_pos (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)) (pow_pos C.L_pos _)
  have key := distGE_oldNbhd (ℓ := ℓ) (X := X) (h𝒳 X hX).oldOrder_lt q 1 x hxX y
    (mem_compl.2 fun h ↦ hy (mem_chainNbhd.2 ⟨X, hX, h⟩))
  rw [one_mul] at key
  change chainWidth C n P ≤ _ at key
  omega

/-- **The collar is wide on both sides of the surface**: a site within `d` of `∂𝒲₂` is farther
than `M R_{h+1} a_{h+1} - d` from every site outside `𝒲₃ \ 𝒲₁`. -/
theorem chainWidth_lt_dinf_add {d : ℕ} {x z : Site C.size} (hx : x ∈ ℓ.chainStrip P 𝒳 d)
    (hz : z ∉ ℓ.chainCollar P 𝒳) : chainWidth C n P < dinf x z + d := by
  obtain ⟨⟨p, hp, hxp⟩, q, hq, hxq⟩ := mem_chainStrip.1 hx
  by_cases hz₁ : z ∈ ℓ.chainNbhd P 𝒳 1
  · have h₁ := h𝒳.chainWidth_lt_dinf hz₁ hq
    have h₂ := dinf_triangle z x q
    rw [dinf_comm z x] at h₂
    omega
  · have hz₃ : z ∉ ℓ.chainNbhd P 𝒳 3 := fun h ↦ hz (mem_chainCollar.2 ⟨h, hz₁⟩)
    have h₁ := h𝒳.chainWidth_lt_dinf hp hz₃
    have h₂ := dinf_triangle p x z
    rw [dinf_comm p x] at h₂
    omega

/-- The sites within the width of the surface lie in `𝒲₃ \ 𝒲₁`. -/
theorem chainStrip_subset_chainCollar {d : ℕ} (hd : d ≤ chainWidth C n P) :
    ℓ.chainStrip P 𝒳 d ⊆ ℓ.chainCollar P 𝒳 := fun x hx ↦ by
  by_contra h
  have := h𝒳.chainWidth_lt_dinf_add hx h
  rw [dinf_self] at this
  omega

/-- `𝒲_q` is a union of cubes of every grid of a side at most `M a_{h+1}`. -/
theorem isUnion_chainNbhd_of_le {e : ℕ} (he : e ≤ C.eM + (P.oldOrder n + 1))
    (he' : e ≤ C.mT + C.k) (q : ℕ) : (C.grid e he').IsUnion (ℓ.chainNbhd P 𝒳 q) :=
  CubeGrid.IsUnion.biUnion fun X hX ↦ (isUnion_oldNbhd (h𝒳 X hX).oldOrder_lt q).of_dvd
    (Scales.grid_side_dvd _ _ (by omega))

/-- `𝒲₃ \ 𝒲₁` is a union of cubes of every grid of a side at most `M a_{h+1}`. -/
theorem isUnion_chainCollar {e : ℕ} (he : e ≤ C.eM + (P.oldOrder n + 1))
    (he' : e ≤ C.mT + C.k) : (C.grid e he').IsUnion (ℓ.chainCollar P 𝒳) :=
  (h𝒳.isUnion_chainNbhd_of_le he he' 3).sdiff (h𝒳.isUnion_chainNbhd_of_le he he' 1)

/-- **`𝒲₃ \ 𝒲₁` lies in the layer `h` of the old sequence** (Core, the proof of
`prop:chain-regular`, "they lie in the layer `h` of the old sequence"), first half: in `Ω''_h`.  A
point of the component `X` outside `W_h ⊇ Z_h ∩ X` lies in `Λ_h ⊆ Ω_h`. -/
theorem chainCollar_subset_chainOldΩ :
    ℓ.chainCollar P 𝒳 ⊆ ℓ.chainOldΩ P 𝒳 (P.oldOrder n) := fun x hx ↦ by
  obtain ⟨hx₃, hx₁⟩ := mem_chainCollar.1 hx
  obtain ⟨X, hX, hxX⟩ := mem_chainNbhd.1 hx₃
  have hlt := (h𝒳 X hX).oldOrder_lt
  have hxX' := (h𝒳 X hX).oldNbhd_subset_unionSites le_rfl hlt (by norm_num) hxX
  rw [chainOldΩ_of_le_oldOrder le_rfl]
  by_contra hΩ
  have hZ : x ∈ ℓ.Z (P.oldOrder n) := mem_compl.2 fun h ↦ hΩ (ℓ.Λ_subset_Ω _ h)
  exact hx₁ (mem_chainNbhd.2 ⟨X, hX, inter_Z_subset_oldNbhd hlt 1 (mem_inter.2 ⟨hZ, hxX'⟩)⟩)

/-- **`𝒲₃ \ 𝒲₁` lies in the layer `h` of the old sequence**, second half: outside `Ω''_{h+1}`, of
which no point lies in `𝒲₃ = Z''_{h+1}`. -/
theorem disjoint_chainCollar_chainOldΩ :
    Disjoint (ℓ.chainCollar P 𝒳) (ℓ.chainOldΩ P 𝒳 (P.oldOrder n + 1)) :=
  disjoint_left.2 fun x hx hΩ ↦ by
    obtain ⟨X, hX, hxX⟩ := mem_chainNbhd.1 (mem_chainCollar.1 hx).1
    have hX' := h𝒳 X hX
    have hlt := hX'.oldOrder_lt
    have hxX' := hX'.oldNbhd_subset_unionSites le_rfl hlt (by norm_num) hxX
    rw [h𝒳.mem_chainOldΩ_iff hX hxX', mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_add_one _) hxX',
      reducedRegion_of_le_baseOrder (Nat.lt_add_one _) hX'.isActive.oldOrder_lt_baseOrder
        (by omega), Nat.add_sub_cancel] at hΩ
    exact hΩ hxX

variable {eMc M₁ : ℕ}

/-- The domains `Ω''_j` which meet `𝒲₃ \ 𝒲₁` have `j ≤ h`. -/
theorem le_oldOrder_of_mem_chainCollar (hL : 28 ≤ C.L) {j : ℕ} {x : Site C.size}
    (hx : x ∈ ℓ.chainCollar P 𝒳) (hxj : x ∈ ℓ.chainOldΩ P 𝒳 j) : j ≤ P.oldOrder n := by
  by_contra! hlt
  exact disjoint_left.1 h𝒳.disjoint_chainCollar_chainOldΩ hx
    ((h𝒳.chainOldSeq hL).Ω_anti (Nat.succ_le_of_lt hlt) hxj)

/-- **`𝖵^c = 1` on the bonds of the layers of the cut sequence in `𝒲₃ \ 𝒲₁`** (Core, the proof of
`prop:chain-regular`, "the data `𝖵^c` equal `1` on their bonds"): these bonds are of the layers
`j ≤ h < n`, with an end in `𝒲₃ ⊆ 𝒵''` and none in `𝒲₁`. -/
theorem chainCutData_eq_one (hL : 28 ≤ C.L) {N : ℕ} {G : GaugeGroup N} {V W₀ : Data G C.toScales}
    {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)}
    (hb : (C.cells j hj).centre b.2 ∈ ℓ.chainCutΩ P 𝒳 eMc M₁ j ∨
      (C.cells j hj).centre (b.2 + unit _ b.1) ∈ ℓ.chainCutΩ P 𝒳 eMc M₁ j)
    (hbY : b ∈ C.bondsWithin j hj (ℓ.chainCollar P 𝒳)) :
    ℓ.chainCutData P 𝒳 V W₀ j b.1 b.2 = 1 := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbY
  obtain ⟨X, hX, -⟩ := mem_chainNbhd.1 (mem_chainCollar.1 h₁).1
  have hjh : j ≤ P.oldOrder n := hb.elim
    (fun h ↦ h𝒳.le_oldOrder_of_mem_chainCollar hL h₁ (chainCutΩ_subset_chainOldΩ j h))
    fun h ↦ h𝒳.le_oldOrder_of_mem_chainCollar hL h₂ (chainCutΩ_subset_chainOldΩ j h)
  refine chainCutData_of_mem_chainCutTrivialBonds hj <| mem_chainCutTrivialBonds.2
    ⟨hjh.trans_lt (h𝒳 X hX).oldOrder_lt, Scales.mem_bondsMeeting.2 (Or.inl <|
      h𝒳.chainNbhd_three_subset_chainReducedRegion (mem_chainCollar.1 h₁).1), fun h ↦ ?_⟩
  exact (Scales.mem_bondsMeeting.1 h).elim (mem_chainCollar.1 h₁).2 (mem_chainCollar.1 h₂).2

end AreSmallOld

/-! ### A minimal configuration next to a set where its data are trivial -/

section TrivialData

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {𝔟 : BoundaryParams C G}
  {K : MinimiserConstants G 𝔟.r C.L} {Q : ComparisonConstants} {Cs a₁ a : ℝ}
  {D : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27} {W Y : Finset (Site C.size)} {V : Data G C.toScales}
  {U : SupportField G W} {B : ℕ → Finset (Site C.size)}

/-- **A minimal configuration with trivial data in `Y` is small in the unit `a_h` far inside `Y`**
(Core, the proof of `prop:chain-regular`, "The configuration `U_{1,2}` next to the surface"), for
the block size `M_c` and the width `σ = M R_{h+1} a_{h+1}` of the regions `𝒲_q`.

Let `U` be minimal on a support `W` of a sequence `D`, for data regular with a constant
`0 ≤ a ≤ a₁` which are `1` on the bonds in `Y ∩ W`, the numbers `C_s`, `a₁` being those of
`HasTrivialDataBound`.  Let `Y` be a union of cubes without points of `Ω_{h+1}`, and `B_d` sets of
sites, the points within `d` of a surface (`hB`), which is at the distance `σ` from the complement
of `Y` (`hBY`), such that the points of `Y` outside `B_ρ`, `ρ` the depth of the minimal sequences,
lie in `Ω_h` (`hΩ`).  Then `U = (e^{ia₀H})^w` on the bonds in `Y ∩ W` as in `HasTrivialDataBound`,
with the bound of `H` at the sites of `B_{σ/2}`.

There are two uses: for the cut sequence and both sides of `∂𝒲₂`
(`Label.AreSmallOld.exists_chainCutMember_eq_spacingMove_one`), and for its inner part, where `Y` is
the complement of `𝒲₁` (`lem:inner-regular`,
`Label.AreSmallOld.exists_chainInnerMinimiser_eq_spacingMove_one`). -/
theorem exists_eq_spacingMove_one_of_data_eq_one (h : 𝔟.IsOfMinimiser K) (hL : 28 ≤ C.L)
    (hn : n ≤ C.k) (hT : K.HasTrivialDataBound 𝔟.hr 𝔟.hG Q Cs a₁)
    (hQ : Q.LayerCondition C.L 𝔟.eMc) (ha₀ : 0 ≤ a) (ha : a ≤ a₁)
    (hW : ∃ W' : D.Support K.eM₁ h.eM₁_le K.R₂, W'.sites = W) (hV : IsRegularData 𝔟.hr D W V a)
    (hU : IsMinimal 𝔟.hr D W 𝔟.hG K.a₀v V U)
    (hY : ∀ e (he : e ≤ C.mT + C.k), e ≤ C.eM + (P.oldOrder n + 1) → (C.grid e he).IsUnion Y)
    (hYn : Disjoint Y (D.Ω (P.oldOrder n + 1)))
    (hB : ∀ {d r x y}, x ∈ B d → dinf y x ≤ r → y ∈ B (r + d))
    (hBY : ∀ {d x z}, x ∈ B d → z ∉ Y → chainWidth C n P < dinf x z + d)
    (hΩ : ∀ x ∈ Y, x ∉ B (C.minimalDepthBound 𝔟.eMc (P.oldOrder n)) → x ∈ D.Ω (P.oldOrder n))
    (hdata : ∀ j (hj : j ≤ C.k), ∀ b ∈ D.layerBonds j hj, b ∈ C.bondsWithin j hj (Y ∩ W) →
      V j b.1 b.2 = 1) :
    ∃ (H : Form1 N C.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site C.size → G.carrier),
      SupportField.restrict (Y ∩ W) (U.extend 1) =
        SupportField.restrict (Y ∩ W) ((1 : GField G C.size).spacingMove hH w) ∧
      (∀ x ∉ D.Ω 1, w x = 1) ∧
      (∀ b ∈ bondsIn (Y ∩ W), b.2 ∉ D.Ω 1 → b.2 + unit _ b.1 ∉ D.Ω 1 → H b.1 b.2 = 0) ∧
      ∀ x ∈ B (chainWidth C n P / 2),
        comparisonFieldSize (1 : GField G C.size) H (C.spacing (P.oldOrder n)) x ≤
          (C.L : ℝ) ^ 8 * Q.Cc C.L * (4 * Cs * K.B₃ * a) := by
  obtain ⟨W, rfl⟩ := hW
  have hh : P.oldOrder n ≤ C.k := (P.oldOrder_le n).trans hn
  have hc := 𝔟.eMc_add_two_le
  have hmT := C.eM_le_mT
  have hhalf := minimalDepthBound_add_le_half_chainWidth (n := n) (P := P) hL hc
  have hp : 0 < C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n :=
    Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  have hph : C.L ^ P.oldOrder n ≤ C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n :=
    Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  have hring : (4 * C.L ^ 𝔟.eMc + 1) * C.L ^ P.oldOrder n =
      4 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) + C.L ^ P.oldOrder n := by ring
  have hmono : ∀ {d d' x}, d ≤ d' → x ∈ B d → x ∈ B d' := fun {d d' x} hd hx ↦ by
    have := hB (r := d' - d) hx ((dinf_self x).trans_le (Nat.zero_le _))
    rwa [Nat.sub_add_cancel hd] at this
  obtain ⟨H, hH, w, heq, hw, hH₀, hsize⟩ := hT D
    (K.fits_of_le rfl 𝔟.heMc h.R₂_mul_M₁_le (by norm_num) le_rfl D) W ha₀ ha hV hU
    𝔟.heMc le_rfl le_rfl hh (hg := by omega) (by omega) (h.M₁_eq.symm ▸ K.M₁_pos) 𝔟.M₁_le
    h.eM₁_le_eMc h.R₂_mul_M₁_le hQ (hY _ _ (by omega)) (hY _ _ (by omega)) hYn
    (fun x hx hxY ↦ hΩ x hx fun hs ↦ by
      obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1 hxY
      have := hBY hs (mem_compl.1 hz)
      omega) hdata
  refine ⟨H, hH, w, heq, hw, hH₀, fun x hx ↦
    hsize (B (C.L ^ P.oldOrder n + chainWidth C n P / 2)) x
      (fun u hu v hv huv ↦ ?_) (disjoint_left.2 fun u hu hu' ↦ ?_) (hB hx ?_)⟩
  · -- a site next to the set lies in the layer of order `h`
    have hv' := hB hu ((dinf_comm v u).trans_le huv)
    have hvY : v ∈ Y := by
      by_contra hvY
      have := hBY hv' hvY
      rw [dinf_self] at this
      omega
    rw [DomainSeq.localisedSeq_Ω_of_le le_rfl, mem_inter]
    refine ⟨hΩ v hvY fun hs ↦ hv (hmono (by omega) hs),
      mem_minimalDomain_of_distGE (by omega) (distGE_singleton_right_iff.2 fun z hz ↦ ?_)⟩
    have h₁ := hBY hv' (mem_compl.1 hz)
    have h₂ := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le (P.oldOrder n)
    rw [mul_assoc] at h₂
    rw [dinf_comm] at h₁
    omega
  · -- the set has no points near the boundary of `Y`
    obtain ⟨z, hz, huz⟩ := mem_siteNbhd.1 hu'
    have := hBY hu (mem_compl.1 hz)
    omega
  · -- the centre of the block of `x` is near `x`
    rw [dinf_comm]
    refine (SmallFieldBlocks.dinf_bc_lt _ x).le.trans (Nat.pow_le_pow_right C.L_pos ?_)
    exact DomainSeq.le_of_mem_Ω (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _))
      (mem_sdiff.1 (DomainSeq.mem_sdiff_sc _ x)).1

end TrivialData

/-! ### The configuration `U_{1,2}` next to the surface -/

namespace AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] (h𝒳 : ℓ.AreSmallOld P 𝒳)
  {𝔟 : BoundaryParams C G} (hL : 28 ≤ C.L) {K : MinimiserConstants G 𝔟.r C.L}
  {Q : ComparisonConstants} {Cs a₁ a : ℝ} {V W₀ : Data G C.toScales}

/-- **The configuration `U_{1,2}` next to the surface `∂𝒲₂`** (Core, the proof of
`prop:chain-regular`, `eq:cut-trivial`), for data `𝖵^c` regular on the cut sequence with a constant
`0 ≤ a ≤ a₁`, the numbers `C_s`, `a₁` being those of `HasTrivialDataBound`.

There are a form `H` with values in `𝔤` and a gauge transformation `w` with `U_{1,2} = (e^{ia₀H})^w`
on the bonds in `(𝒲₃ \ 𝒲₁) ∩ W⁺`, `w = 1` at the sites off the first domain `Ω^c₁` of the cut
sequence, `H = 0` on the bonds in `(𝒲₃ \ 𝒲₁) ∩ W⁺` with no end in `Ω^c₁`, and
`a_h‖H(x)‖ + a_h²‖(∇H)(x)‖ + a_h³‖(D^*DH)(x)‖ + a_h³‖(ΔH)(x)‖ ≤ L⁸ C_c · 4 C_s B₃ a`
at every site `x` within half the width `M R_{h+1} a_{h+1}` of the surface.  The Core's constant is
the case `a = 2 a_⋆`. -/
theorem exists_chainCutMember_eq_spacingMove_one (h : 𝔟.IsOfMinimiser K)
    (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hT : K.HasTrivialDataBound 𝔟.hr 𝔟.hG Q Cs a₁)
    (ha₁ : a₁ ≤ K.a₁v) (hQ : Q.LayerCondition C.L 𝔟.eMc) (ha₀ : 0 ≤ a) (ha : a ≤ a₁)
    (hV : IsRegularData 𝔟.hr cutSeq[h𝒳, hL, 𝔟] ℓ.supportPlus (ℓ.chainCutData P 𝒳 V W₀) a) :
    ∃ (H : Form1 N C.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site C.size → G.carrier),
      SupportField.restrict (ℓ.chainCollar P 𝒳 ∩ ℓ.supportPlus)
          ((h𝒳.chainCutMember 𝔟 hL V W₀).extend 1) =
        SupportField.restrict (ℓ.chainCollar P 𝒳 ∩ ℓ.supportPlus)
          ((1 : GField G C.size).spacingMove hH w) ∧
      (∀ x ∉ ℓ.chainCutΩ P 𝒳 𝔟.eMc 𝔟.M₁ 1, w x = 1) ∧
      (∀ b ∈ bondsIn (ℓ.chainCollar P 𝒳 ∩ ℓ.supportPlus), b.2 ∉ ℓ.chainCutΩ P 𝒳 𝔟.eMc 𝔟.M₁ 1 →
        b.2 + unit _ b.1 ∉ ℓ.chainCutΩ P 𝒳 𝔟.eMc 𝔟.M₁ 1 → H b.1 b.2 = 0) ∧
      ∀ x ∈ ℓ.chainStrip P 𝒳 (chainWidth C n P / 2),
        comparisonFieldSize (1 : GField G C.size) H (C.spacing (P.oldOrder n)) x ≤
          (C.L : ℝ) ^ 8 * Q.Cc C.L * (4 * Cs * K.B₃ * a) := by
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_supportPlus ℓ
  have hc := 𝔟.eMc_add_two_le
  exact exists_eq_spacingMove_one_of_data_eq_one h hL ℓ.ord_le hT hQ ha₀ ha
    ⟨h𝒳.chainCutSupport hL 𝔟.M₁_le hc W, hW⟩ hV
    (h.a₀v_eq ▸ (h.minimiserUniquenessHyp_chainCutSeq hK h𝒳 hL).isMinimal_measurableAxialMinimiser _
      (hV.mono (h.a₁v_eq.symm ▸ ha.trans ha₁)))
    (fun _ he' he ↦ h𝒳.isUnion_chainCollar he he')
    (h𝒳.disjoint_chainCollar_chainOldΩ.mono_right (chainCutΩ_subset_chainOldΩ _))
    mem_chainStrip_of_dinf_le h𝒳.chainWidth_lt_dinf_add
    (fun x hx ↦ mem_chainCutΩ_of_notMem_chainStrip 𝔟.M₁_le (by omega)
      (h𝒳.chainCollar_subset_chainOldΩ hx) le_rfl)
    fun j hj b hb hbY ↦ h𝒳.chainCutData_eq_one hL hj ((DomainSeq.mem_layerBonds _).1 hb).1
      (Scales.bondsWithin_mono inter_subset_left hbY)

end AreSmallOld

end Label

end WilsonLoop

end CoreLean
