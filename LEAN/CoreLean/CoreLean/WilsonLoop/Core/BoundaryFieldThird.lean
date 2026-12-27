module

public import CoreLean.WilsonLoop.Core.BoundaryFieldFirst
public import CoreLean.WilsonLoop.Core.BoundaryFieldFrame
public import CoreLean.WilsonLoop.Core.ChainFieldsNonempty
public import CoreLean.WilsonLoop.Core.LastTestsConditions
public import CoreLean.WilsonLoop.Core.LastTestsSupports
public import CoreLean.WilsonLoop.Core.SequenceSiteDistanceBall
public import CoreLean.WilsonLoop.Core.StageCubes

/-!
# The third field of the chain near the boundary of its domain — `lem:boundary-field-third`

The third field `𝐇₁` of the chain is formed for the sequence of the label, at the pair of the second
configuration, which is continued across `∂𝒲₂` by the fields of the term.  Beside its constraint
field `𝔟₁` it has the source `G̃(s₁)𝔧` of `eq:cut-source`, which lives next to `𝒲₂` and is not small
with the coupling.  This file proves that near the boundary of the domain `Y₁` the field
`𝐇'₁ = Ad_{k₂}⁻¹𝐇₁` is at most `C₃₈ e^{112κ₁ - δ₅M}(ϑ' + e^{-δ₅LMR_{h+1}/8}Σ) 4^{-(n-m)}` in the
units of the lattice: the source is seen from the boundary through the layer `h` around `𝒲₂`.

The set `Λ X` in a component `X` in which `𝔟₁` may be nonzero is a parameter: the theorem asks only
that these sets be regions of sources (`Label.AreSmallOld.IsSourceRegion`) and contain `𝒲₃ ∩ X`.
Both are proved for the sets `X^{∼-1}`, on whose bonds `𝔟₁` is taken, and `X^{∼-2}`
(`Label.componentInterior`).

## Main definitions

* `Label.cutSourceNbhd`: the set `N_𝒲` of the points within `½MR_{h+1}a_{h+1}` of `𝒲₂`.

## Main statements

* `Label.AreSmallOld.isSourceRegion_componentInterior`: the sets `X^{∼-1}` and `X^{∼-2}` are regions
  of sources for the sequence of the label.
* `Label.exists_mem_bondsMeeting_of_thirdFieldRows_ne_zero`: the constraint field of `𝐇₁` is zero on
  the bonds with no end in a set `X^{∼-1}`.
* `Label.AreSmallOld.IsSourceRegion.le_siteDist_cutSourceNbhd`: the weighted distance of `N_𝒲` from
  the boundary of a domain is at least `¼LMR_{h+1}`.
* `exists_thirdField_boundary`: `lem:boundary-field-third`.
* `Label.AreSmallOld.exists_unit_thirdField_le`: its case for `Label.AreSmallOld.thirdField`.
* `Label.AreSmallOld.thirdField_boundary_hypotheses_one`: its hypotheses hold at the trivial pair.

## References

* Core, `lem:boundary-field-third`, `eq:boundary-field-third`, `eq:cut-source`,
  `eq:cut-source-supposition`, `eq:third-constraint`, `eq:second-pair-frame`, `def:chain-fields`,
  `lem:second-sequence`, `def:cascade`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks Lattices SeqDom SequenceIndex Transports WalkFamilies WalkLocal

open scoped Label

variable {N : ℕ}

/-! ### The norms of a field near a site -/

section Congr

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  {𝔖 : LocalisedSetting he R he' R'} {β a : ℝ} {U : Config N S.size} {c c' : Form1 N S.size}
  {x y : Site S.size}

/-- `N(c; y)` reads the form `c` within the distance `1` of `y`. -/
theorem unitNorm_congr_form (h : ∀ μ x, dinf y x ≤ 1 → c μ x = c' μ x) :
    unitNorm U c a y = unitNorm U c' a y := by
  have h₀ (μ) : c μ y = c' μ y := h μ y ((dinf_self y).trans_le zero_le_one)
  have h₁ (μ ν) : c μ (y + unit _ ν) = c' μ (y + unit _ ν) := h μ _ (by
    rw [dinf_comm]; exact dinf_add_unit y ν)
  simp only [unitNorm, gradU, Dfw, h₀, h₁]

/-- `[c]_β(y)` reads the form `c` within the distance `a_m + 1` of `y`, for `y` in the layer `m`. -/
theorem LocalisedSetting.unitHolder_congr_form
    (h : ∀ μ x, dinf y x ≤ S.L ^ 𝔖.D.toDomSeq.sc y + 1 → c μ x = c' μ x) :
    𝔖.unitHolder β U c y = 𝔖.unitHolder β U c' y := by
  have hgrad {z : Site S.size} (hz : dinf y z ≤ S.L ^ 𝔖.D.toDomSeq.sc y) (i) :
      gradU (S.spacing 0 : ℂ) U c i z = gradU (S.spacing 0 : ℂ) U c' i z := by
    have h₁ : dinf y (z + unit _ i.1) ≤ S.L ^ 𝔖.D.toDomSeq.sc y + 1 := by
      refine (dinf_triangle y z _).trans (Nat.add_le_add hz ?_)
      rw [dinf_comm]
      exact dinf_add_unit z i.1
    simp only [gradU, Dfw, h i.2 z (hz.trans (Nat.le_succ _)), h i.2 _ h₁]
  have hy := hgrad ((dinf_self y).trans_le (Nat.zero_le _))
  refine congrArg (fun T : Set ℝ ↦ 𝔖.D.spacingAt y ^ 2 * sSup T) (Set.ext fun t ↦ ?_)
  constructor <;> rintro ⟨i, z, hzX, γ, hne, hz, hγ, ht⟩ <;>
    refine ⟨i, z, hzX, γ, hne, hz, hγ, ht.trans ?_⟩ <;>
    rw [hgrad ((dinf_le_d1 _ _).trans hz) i, hy i]

end Congr

/-! ### The regions of the sources -/

/-- **`R_j ≥ L`** for an admissible system of parameters with `log γ^{-2} > 1` (Core, the proof of
`lem:relic-reach`(ii)). -/
theorem StepNumbers.IsAdmissible.L_le_R {s : StepNumbers} {D : ThresholdData} {C : CubeSystem}
    (h : s.IsAdmissible D C) (hγ : 1 < logInv D.γ) {j : ℕ} (hj : j ≤ C.k) : C.L ≤ C.R j := by
  have h₁ : 1 < logInv (s.ĝ j) ^ D.r :=
    Real.one_lt_rpow (hγ.trans_le (h.logInv_ge hj)) (two_pos.trans_le D.two_le_r)
  exact CubeSystem.L_le_R_of_one_lt (by exact_mod_cast h₁.trans_le (h.R_least j hj).1)

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **`Ω_{h+1}` does not meet `W_h^{∼3}`** (Core, the proof of `lem:second-sequence`: around `𝒲₂`
the old sequence has the layer `h`). -/
theorem IsSmallOld.notMem_Ω_of_mem_oldNbhd_three {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) :
    x ∉ ℓ.Ω (P.oldOrder n + 1) := fun h ↦
  (mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_add_one _)
    (hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num) hx)).1
      (hX.Ω_subset_reducedΩ _ h) (by rwa [hX.reducedRegion_oldOrder_add_one])

/-- **The constraint field of `𝐇₁` is zero on the bonds with no end in a set `X^{∼-1}`**, `X ∈ 𝒳`
(Core `def:chain-fields`: it is taken on the bonds with both ends in such a set). -/
theorem exists_mem_bondsMeeting_of_thirdFieldRows_ne_zero {eW : ℕ} {hw : eW ≤ C.eM}
    {V₀ : ComplexData N C.toScales} {U₂ : Config N C.size}
    {c : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom} (h : ℓ.thirdFieldRows hw 𝒳 V₀ U₂ c ≠ 0) :
    ∃ X ∈ 𝒳, (c.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
      C.bondsMeeting c.scale c.2.1 (ℓ.componentInterior X) := by
  unfold thirdFieldRows DomainSeq.cutRows at h
  obtain ⟨X, hX, hc⟩ := mem_biUnion.1 (by_contra fun h' ↦ h (ite_eq_right h'))
  exact ⟨X, hX, Scales.mem_bondsMeeting.2 (.inl (Scales.mem_bondsWithin.1 hc).1)⟩

namespace AreSmallOld

/-- **The regions `X^{∼-1}` and `X^{∼-2}` are regions of sources for the sequence of the label**
(Core `lem:boundary-field-third`, "The distances": "at a distance of at least
`(R_n - 1)Ma_n ≥ 6Ma_n` from the complement of their component", and `X \ X^{∼-2} ⊂ Ω_n`), if
`R_n ≥ 7`.  For an admissible system of parameters with a small `γ` even `R_n ≥ L`
(`StepNumbers.IsAdmissible.L_le_R`). -/
theorem isSourceRegion_componentInterior (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {eW : ℕ}
    (hw : eW ≤ C.eM) (hR : 7 ≤ C.R n) {q : ℕ} (hq₁ : 1 ≤ q) (hq : q ≤ 2) :
    h𝒳.IsSourceRegion hL (ℓ.componentInterior · q) (ℓ.toDomainSeq.reblock eW hw) where
  distGE X _ := by
    refine (distGE_componentInterior X q).mono ?_ Subset.rfl Subset.rfl
    calc 7 * (C.M * C.L ^ n) ≤ C.R n * (C.M * C.L ^ n) := Nat.mul_le_mul_right _ hR
      _ = 1 * (C.M * C.R n * C.L ^ n) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hq₁
  subset i := by
    rw [chainNewSeq_Ω]
    exact (h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i)
  mem_Ω i x hx h := by
    rw [chainNewSeq_Ω, chainNewΩ] at hx
    split_ifs at hx with hin
    swap
    · simp at hx
    by_cases hxZ : x ∈ ℓ.treatedRegion 𝒳
    · obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hxZ
      by_contra hxΩ
      refine h X hX (componentInterior_anti X hq ?_)
      rw [← (h𝒳 X hX).unionSites_sdiff_Ω_eq_componentInterior_two]
      exact mem_sdiff.2 ⟨hxX, fun h' ↦ hxΩ (ℓ.toDomainSeq.Ω_anti (by omega) h')⟩
    · exact (mem_chainOldΩ_of_notMem_treatedRegion hxZ).1 ((mem_union.1 hx).resolve_right hxZ)

/-- `𝒲₃` lies in the regions `X^{∼-q}`, `q ≤ 2`. -/
theorem oldNbhd_three_subset_componentInterior (h𝒳 : ℓ.AreSmallOld P 𝒳)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) {q : ℕ} (hq : q ≤ 2) :
    ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ ℓ.componentInterior X q :=
  ((h𝒳 X hX).oldNbhd_subset_componentInterior_two le_rfl (h𝒳 X hX).oldOrder_lt (by norm_num)).trans
    (componentInterior_anti X hq)

variable (ℓ P 𝒳) in
/-- **The set `N_𝒲`** of the points within the distance `σ/2` of `𝒲₂`, `σ = MR_{h+1}a_{h+1}` (Core
`lem:boundary-field-third`), in which the source `eq:cut-source` lives. -/
def _root_.CoreLean.WilsonLoop.Label.cutSourceNbhd : Finset (Site C.size) :=
  siteNbhd (ℓ.chainNbhd P 𝒳 2)
    (C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) / 2)

/-- The points within `σ` of `𝒲₂` lie in `𝒲₃` (Core, the proof of `lem:second-sequence`). -/
theorem exists_mem_oldNbhd_three (h𝒳 : ℓ.AreSmallOld P 𝒳) {x w : Site C.size}
    (hw : w ∈ ℓ.chainNbhd P 𝒳 2)
    (hx : dinf w x ≤ C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)) :
    ∃ X ∈ 𝒳, x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := by
  obtain ⟨X, hX, hwX⟩ := mem_chainNbhd.1 hw
  refine ⟨X, hX, by_contra fun hx' ↦ ?_⟩
  have h₁ := distGE_oldNbhd (h𝒳 X hX).oldOrder_lt 2 1 w hwX x (mem_compl.2 hx')
  have h₂ : 0 < C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := by
    unfold CubeSystem.M CubeSystem.R
    have := C.L_pos
    positivity
  omega

/-- The set `N_𝒲` lies in the regions of the sources which contain `𝒲₃`. -/
theorem exists_mem_of_mem_cutSourceNbhd (h𝒳 : ℓ.AreSmallOld P 𝒳)
    {Λ : Finset (C.pi n ℓ.ord_le).Idx → Finset (Site C.size)}
    (hΛ : ∀ X ∈ 𝒳, ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ Λ X) {v : Site C.size}
    (hv : v ∈ ℓ.cutSourceNbhd P 𝒳) : ∃ X ∈ 𝒳, v ∈ Λ X := by
  obtain ⟨w, hw, hvw⟩ := mem_siteNbhd.1 hv
  rw [dinf_comm] at hvw
  obtain ⟨X, hX, h⟩ := h𝒳.exists_mem_oldNbhd_three hw (hvw.trans (Nat.div_le_self _ _))
  exact ⟨X, hX, hΛ X hX h⟩

/-- **The source is seen from the boundary of the domain through the layer `h` around `𝒲₂`** (Core
`lem:boundary-field-third`, "The distances"): the weighted distance of a point of `N_𝒲` from the
point `bc(y)` of the determining set, for a site `y` near the boundary of a domain, is at least
`¼LMR_{h+1}`; the Core has `½LMR_{h+1}`, and uses the half of it. -/
theorem IsSourceRegion.le_siteDist_cutSourceNbhd {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L}
    {Λ : Finset (C.pi n ℓ.ord_le).Idx → Finset (Site C.size)} {eW : ℕ} {hw : eW ≤ C.eM}
    (hS : h𝒳.IsSourceRegion hL Λ (ℓ.toDomainSeq.reblock eW hw))
    (hΛ : ∀ X ∈ 𝒳, ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ Λ X) {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {y : Site C.size} {r : ℕ}
    (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y) r)
    (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y)ᶜ r)
    (hr : r + 2 * C.L ^ n ≤ 2 * (C.M * C.L ^ n)) {v : Site C.size}
    (hv : v ∈ ℓ.cutSourceNbhd P 𝒳) :
    (C.L * C.M * C.R (P.oldOrder n + 1) / 4 : ℝ) ≤ (ℓ.toDomainSeq.reblock eW hw).siteDist v
      (SmallFieldBlocks.bc (ℓ.toDomainSeq.reblock eW hw).toDomSeq y) := by
  set D := ℓ.toDomainSeq.reblock eW hw
  set y' := SmallFieldBlocks.bc D.toDomSeq y
  set σ := C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1)
  obtain ⟨w, hw₂, hvw⟩ := mem_siteNbhd.1 hv
  have hyy' : dinf y y' ≤ C.L ^ n := by
    have := (dinf_bc_lt (S := D.toSeqDom) (y.cast D.size_eq_N0)).le
    rw [D.bc_toSeqDom_cast, dinf_cast, D.sc_toSeqDom_cast] at this
    exact this.trans (Nat.pow_le_pow_right C.L_pos (hS.sc_le y))
  -- the point `y'` lies outside `𝒲₃`
  have hfar : σ < dinf w y' := by
    by_contra! h
    obtain ⟨X, hX, hyX⟩ := h𝒳.exists_mem_oldNbhd_three hw₂ h
    have h₁ := hS.le_dinf hY hX (hΛ X hX hyX) hy hy'
    rw [dinf_comm] at h₁
    have h₂ : 0 < C.M * C.L ^ n := Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
    omega
  have h₁ := dinf_triangle w v y'
  rw [dinf_comm w v] at h₁
  rw [D.siteDist_comm]
  refine le_trans ?_ (D.div_pow_le_siteDist_of_ball (m := P.oldOrder n) (r := σ - σ / 2) (x := y')
    (y := v) (fun x hx hxΩ ↦ ?_) (by rw [dinf_comm y' v]; omega))
  · have hL₀ : (0 : ℝ) < (C.L : ℝ) ^ P.oldOrder n := pow_pos (by exact_mod_cast C.L_pos) _
    rw [le_div_iff₀ hL₀]
    have h₂ : (σ : ℝ) ≤ 2 * (σ - σ / 2 : ℕ) := by
      exact_mod_cast (by omega : σ ≤ 2 * (σ - σ / 2))
    have h₃ : (σ : ℝ) = C.L * C.M * C.R (P.oldOrder n + 1) * C.L ^ P.oldOrder n := by
      simp only [σ]
      push_cast
      ring
    have h₄ : (0 : ℝ) ≤ σ := Nat.cast_nonneg _
    linarith
  · have h₂ := dinf_triangle w v x
    rw [dinf_comm w v] at h₂
    obtain ⟨X, hX, hxX⟩ := h𝒳.exists_mem_oldNbhd_three (x := x) hw₂ (by omega)
    exact (h𝒳 X hX).notMem_Ω_of_mem_oldNbhd_three hxX hxΩ

end AreSmallOld

end Label

/-! ### The third field -/

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

variable (G hG) in
/-- **The third field of the chain near the boundary of its domain** (Core
`lem:boundary-field-third`): let `K_𝔳` be a number which depends on `L` and `G` only.  For the
numbers `C₁₉` and `δ₅ = θ/2` of `prop:parameter-field` there is a number `C₃₈`, chosen before the
block size, the label and the fields, with the following property.  Let the domain `Y₁` contain
every component of `𝒳` which it meets, let `δ₅M ≥ 2`, and let the sets `Λ X` be regions of sources
for the sequence of the label which contain `𝒲₃ ∩ X`; the sets `X^{∼-1}` are such regions
(`Label.AreSmallOld.isSourceRegion_componentInterior`,
`Label.AreSmallOld.oldNbhd_three_subset_componentInterior`).  Let `F` be a frame `𝒫'₂` of the pair
`𝒫₂`, whose transformation `𝗄₂` has values in `Gᶜ` and `‖Ad_{𝗄₂}⁻¹‖ ≤ 16` on `Y₂`, admissible on the
cubes of the field, which is `lem:glued-admissible`.  Let the constraint field `𝔟₁` be zero on the
bonds with no end in a set `Λ X`, as that of `𝐇₁` is for `Λ X = X^{∼-1}`
(`Label.exists_mem_bondsMeeting_of_thirdFieldRows_ne_zero`), and at most `K_𝔳ϑ'` in the units on
`Y₂` (`eq:third-constraint`), and let the source `𝔣' = Ad_{𝗄₂}⁻¹G̃(s₁)𝔧` satisfy
`‖𝔣'‖_{y,β} ≤ Σe^{-δ₅d(y, N_𝒲)}` (`eq:cut-source-supposition`; `Σ` is `τ₁` here).  Let
`e^{112κ₁}(2⁴K_𝔳ϑ' + Σ) ≤ c₁₂`, with room for a factor `a ≥ 1`; the Core supposes
`2⁸e^{112κ₁}(K_𝔳ϑ' + Σ) ≤ c₁₂`, which gives it with `a = 2⁴`.
Then

* the field `𝐇₁` of `eq:chain-fields` is defined, with the room `a`;
* let near the boundary of `Y₁` be `W₂ = e^{ia₀A₂}U` over a gauge field `U`, with `a‖A₂‖` and
  `a²‖∇_U A₂‖` at most `1/(6L³)`, and let `𝗄₂ = k₂` there, as outside the boxes
  (`eq:second-pair-frame`).  At the sites `y` within `7M_c a_n` of `Y₁` and of its complement, in
  the layer `m` of the sequence of the label, the field `𝐇'₁ = Ad_{k₂}⁻¹𝐇₁` satisfies
  `N(𝐇'₁; y) + [𝐇'₁]_β(y) ≤ C₃₈ e^{112κ₁ - δ₅M}(ϑ' + e^{-δ₅LMR_{h+1}/8}Σ) 4^{-(n-m)}`
  (`eq:boundary-field-third`);
* for admissible radii `ρ_{0,i} = cĝ_i(log ĝ_i^{-2})^q`, `eq:boundary-field-condition` holds for
  `𝐇'₁` with a number `b`, `c_∂ν₁` in the Core, if the right side without its last factor is at most
  `bρ_{0,n}`.

In the Core `eq:third-constraint` is proved from `lem:stage-frame`, `prop:box-pair` and
`prop:second-configuration`; here it is a hypothesis on `𝔟₁`, and `ϑ'` is any number for which it
holds.  The hypotheses hold together at the trivial pair
(`Label.AreSmallOld.thirdField_boundary_hypotheses_one`). -/
theorem exists_thirdField_boundary (L : ℕ) {K𝔳 : ℝ} (hK𝔳 : 0 ≤ K𝔳) :
    ∀ C₁₉ θ : ℝ, 0 ≤ C₁₉ → ∃ C₃₈ ≥ (0 : ℝ), ∀ (C : CubeSystem), C.L = L →
      ∀ (n : ℕ) (ℓ : Label C n) (P : OperationParams)
        (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
        (eMc : ℕ), eMc + 2 ≤ C.eM →
      ∀ (Y₁ Y₂ A₀ : Finset (C.pi n ℓ.ord_le).Idx),
      (∀ X ∈ 𝒳, (X ∩ Y₁).Nonempty → X ⊆ Y₁) → A₀ ⊆ Y₂ →
      ∀ (Λ : Finset (C.pi n ℓ.ord_le).Idx → Finset (Site C.size)) (eW : ℕ) (hw : eW ≤ C.eM),
      h𝒳.IsSourceRegion hL Λ (ℓ.toDomainSeq.reblock eW hw) →
      (∀ X ∈ 𝒳, ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ Λ X) →
      ∀ (κ : ℝ) (E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ),
      E.C₁₉ = C₁₉ → E.θ = θ → E.β ≤ 1 → 2 ≤ θ / 2 * C.M →
      ∀ (F : PairFrame N C.size), F.IsBoundedOn G ((C.pi n ℓ.ord_le).unionSites Y₂) →
      ∀ s₁ : (C.pi n ℓ.ord_le).Idx → ℂ, (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined E A₀ s₁ F
        (Cubes.shrink 1 Y₂) →
      ∀ (𝔟₁ : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom → Matrix (Fin N) (Fin N) ℂ)
        (𝔧 : Form1 N C.size) (ϑ' τ₁ : ℝ), 0 ≤ ϑ' → 0 ≤ τ₁ →
      (∀ c : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom,
        (C.cells c.scale c.2.1).centre ((ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
          (C.pi n ℓ.ord_le).unionSites Y₂ → 𝔟₁ c ∈ G.lieC ∧ c.ac * ‖𝔟₁ c‖ ≤ K𝔳 * ϑ') →
      (∀ c, 𝔟₁ c ≠ 0 → ∃ X ∈ 𝒳, (c.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
        C.bondsMeeting c.scale c.2.1 (Λ X)) →
      (ℓ.toDomainSeq.reblock eW hw).DecaysFrom (ℓ.cutSourceNbhd P 𝒳)
        (F.config.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) E.β (θ / 2) τ₁
        ((ℓ.toDomainSeq.reblock eW hw).cubeForce E A₀ s₁ F 𝔧) →
      ∀ a : ℝ, 1 ≤ a → a * Real.exp (112 * κ) * (16 * (K𝔳 * ϑ') + τ₁) ≤ E.c₁₂ →
      (ℓ.toDomainSeq.reblock eW hw).IsSmallCubeSource E A₀ s₁ F a 𝔧 𝔟₁ ∧
      ∀ (U : GField G C.size) (α : ℝ) (A : Form1 N C.size), 6 * (C.L : ℝ) ^ 3 * α ≤ 1 →
      F.IsOverOn (ℓ.toDomainSeq.reblock eW hw) U.toConfig α A
        (siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₁) (9 * (C.L ^ eMc * C.L ^ n)) ∩
          siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₁)ᶜ (9 * (C.L ^ eMc * C.L ^ n))) →
      ∀ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ x ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₁) (9 * (C.L ^ eMc * C.L ^ n)),
        x ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₁)ᶜ (9 * (C.L ^ eMc * C.L ^ n)) →
          k₂ x = F.gauge x) →
      ∀ (e' R' : ℕ) (he' : e' ≤ C.mT)
        (𝔖 : LocalisedSetting (hw.trans C.eM_le_mT) (27 * C.L ^ (C.eM - eW)) he' R'),
      𝔖.D = ℓ.toDomainSeq.reblock eW hw →
      (∀ y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₁) (7 * (C.L ^ eMc * C.L ^ n)),
        y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₁)ᶜ (7 * (C.L ^ eMc * C.L ^ n)) →
        unitNorm U.toConfig
            (AdF1 k₂⁻¹ ((ℓ.toDomainSeq.reblock eW hw).paramCubeSourceField E A₀ s₁ F 𝔧 𝔟₁))
            (𝔖.D.spacingAt y) y +
          𝔖.unitHolder E.β U.toConfig
            (AdF1 k₂⁻¹ ((ℓ.toDomainSeq.reblock eW hw).paramCubeSourceField E A₀ s₁ F 𝔧 𝔟₁)) y ≤
          C₃₈ * Real.exp (112 * κ - θ / 2 * C.M) *
            (ϑ' + Real.exp (-(1 / 8 * (θ / 2) * (C.L * C.M * C.R (P.oldOrder n + 1)))) * τ₁) *
              (1 / 4) ^ (n - 𝔖.D.toDomSeq.sc y)) ∧
      ∀ (s : StepNumbers) (D : ThresholdData), s.IsAdmissible D C → D.γ < 1 →
      ∀ c q b : ℝ, 0 ≤ c → 0 ≤ q → 0 ≤ b →
      C₃₈ * Real.exp (112 * κ - θ / 2 * C.M) *
        (ϑ' + Real.exp (-(1 / 8 * (θ / 2) * (C.L * C.M * C.R (P.oldOrder n + 1)))) * τ₁) ≤
          b * (c * s.ĝ n * logInv (s.ĝ n) ^ q) →
      𝔖.IsBoundarySmall E.β U.toConfig
        (AdF1 k₂⁻¹ ((ℓ.toDomainSeq.reblock eW hw).paramCubeSourceField E A₀ s₁ F 𝔧 𝔟₁))
        ((C.pi n ℓ.ord_le).unionSites Y₁) (7 * (C.L ^ eMc * C.L ^ n)) n b
        fun i ↦ c * s.ĝ i * logInv (s.ĝ i) ^ q := by
  intro C₁₉ θ hC₁₉
  have hconst := boundaryFieldConst_nonneg L hC₁₉ θ
  refine ⟨boundaryFieldConst L C₁₉ θ * (K𝔳 + 1), by positivity, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL eMc heMc Y₁ Y₂ A₀ hY₁ hA₀ Λ eW hw hS hΛ κ E hE₁₉ hEθ hEβ hθM F hF s₁
    hdef 𝔟₁ 𝔧 ϑ' τ₁ hϑ' hτ hrow hrow₀ h𝔧 a ha hc₁₂
  subst hCL hE₁₉ hEθ
  have hr₀ : 0 ≤ K𝔳 * ϑ' := by positivity
  have hsub : (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes A₀ s₁) ⊆
      (C.pi n ℓ.ord_le).unionSites Y₂ :=
    CubeGrid.unionSites_mono (hdef.parameters.fieldCubes_subset.trans
      (union_subset hA₀ (Cubes.shrink_subset 1 Y₂)))
  refine ⟨.of_isBoundedOn (hF.mono hsub) (fun c hc ↦ hrow c (hsub hc)) h𝔧 (zero_le_one.trans ha)
    hr₀ hc₁₂, ?_⟩
  intro U α A hα hFU k₂ hk₂ e' R' he' 𝔖 h𝔖
  set H := (ℓ.toDomainSeq.reblock eW hw).paramCubeSourceField E A₀ s₁ F 𝔧 𝔟₁
  have hbound (y) (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₁)
      (7 * (C.L ^ eMc * C.L ^ n))) (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₁)ᶜ
        (7 * (C.L ^ eMc * C.L ^ n))) :
      unitNorm U.toConfig (AdF1 k₂⁻¹ H) (𝔖.D.spacingAt y) y +
          𝔖.unitHolder E.β U.toConfig (AdF1 k₂⁻¹ H) y ≤
        boundaryFieldConst C.L E.C₁₉ E.θ * (K𝔳 + 1) * Real.exp (112 * κ - E.θ / 2 * C.M) *
          (ϑ' + Real.exp (-(1 / 8 * (E.θ / 2) * (C.L * C.M * C.R (P.oldOrder n + 1)))) * τ₁) *
            (1 / 4) ^ (n - 𝔖.D.toDomSeq.sc y) := by
    -- near `y` the transformation is that of the frame
    have hk (μ x) (hx : dinf y x ≤ C.L ^ 𝔖.D.toDomSeq.sc y + 1) :
        AdF1 k₂⁻¹ H μ x = AdF1 F.gauge⁻¹ H μ x := by
      rw [congrArg (·.toDomSeq.sc y) h𝔖] at hx
      have hx' := mem_inter.1 (hS.mem_boundary hy hy' hx)
      simp only [AdF1, Pi.inv_apply, hk₂ x hx'.1 hx'.2]
    rw [unitNorm_congr_form fun μ x hx ↦ hk μ x (hx.trans (Nat.le_add_left _ _)),
      LocalisedSetting.unitHolder_congr_form hk]
    refine (hS.unit_paramCubeSourceField_le heMc hY₁ hEβ hθM hdef (hF.mono hsub)
      (fun c hc ↦ hrow c (hsub hc)) hrow₀ hr₀ U.isGaugeField_toConfig hα hFU 𝔖 h𝔖 hy hy' hτ h𝔧
      (fun v hv ↦ h𝒳.exists_mem_of_mem_cutSourceNbhd hΛ hv)
      (q := C.L * C.M * C.R (P.oldOrder n + 1) / 4) (fun x hx v hv ↦ ?_) ?_).trans ?_
    · have hx' := mem_inter.1 (hS.mem_boundary hy hy' hx)
      refine hS.le_siteDist_cutSourceNbhd hΛ hY₁ hx'.1 hx'.2 ?_ hv
      have h₁ := C.pow_eMc_le_M hL heMc
      have h₂ := Nat.pow_pos (n := eMc) C.L_pos
      calc _ = (9 * C.L ^ eMc + 2) * C.L ^ n := by ring
        _ ≤ 2 * C.M * C.L ^ n := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    · refine le_trans ?_ hc₁₂
      have : 0 ≤ Real.exp (112 * κ) * (16 * (K𝔳 * ϑ') + τ₁) := by positivity
      nlinarith
    · have h₁ : K𝔳 * ϑ' +
          Real.exp (-(E.θ / 4 * (C.L * C.M * C.R (P.oldOrder n + 1) / 4))) * τ₁ ≤
          (K𝔳 + 1) * (ϑ' + Real.exp (-(1 / 8 * (E.θ / 2) *
            (C.L * C.M * C.R (P.oldOrder n + 1)))) * τ₁) := by
        rw [show E.θ / 4 * (C.L * C.M * C.R (P.oldOrder n + 1) / 4 : ℝ) =
          1 / 8 * (E.θ / 2) * (C.L * C.M * C.R (P.oldOrder n + 1)) by ring]
        have h₂ := Real.exp_pos (-(1 / 8 * (E.θ / 2) *
            (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ)))
        have h₃ := mul_nonneg h₂.le hτ
        nlinarith [mul_nonneg hK𝔳 h₃]
      calc _ ≤ boundaryFieldConst C.L E.C₁₉ E.θ * Real.exp (112 * κ - E.θ / 2 * C.M) *
            ((K𝔳 + 1) * (ϑ' + Real.exp (-(1 / 8 * (E.θ / 2) *
              (C.L * C.M * C.R (P.oldOrder n + 1)))) * τ₁)) *
                (1 / 4) ^ (n - 𝔖.D.toDomSeq.sc y) := by gcongr
        _ = _ := by ring
  refine ⟨hbound, fun s D hs hγ c q b hc hq hb hroom ↦ ?_⟩
  refine .of_quarter_pow ?_ (hs.radius_le_two_mul hγ hc hq ℓ.ord_le)
    (fun i hi ↦ hs.radius_nonneg hγ hc (hi.trans ℓ.ord_le)) hb hroom hbound
  rw [h𝔖]
  exact hS.Ω_succ

variable (G hG) in
/-- **`lem:boundary-field-third` for the field `𝐇₁` of `eq:chain-fields`**: the case of
`exists_thirdField_boundary` in which the centre is that of the third field, the source is `𝔧` of
`eq:cut-source`, and the constraint field is `𝖻(𝖵^{(0)}[𝐔], 𝖵^{(0)}_{c₂})`, which lives on the sets
`X^{∼-1}`.  The first conclusion is the condition on `𝐇₁` in `Label.AreSmallOld.IsBodyDefined`, the
second is `eq:boundary-field-third`, here with the transformation of the frame for `k₂`. -/
theorem Label.AreSmallOld.exists_unit_thirdField_le (L : ℕ) {K𝔳 C₁₉ : ℝ} (hK𝔳 : 0 ≤ K𝔳)
    (hC₁₉ : 0 ≤ C₁₉) (θ : ℝ) : ∃ C₃₈ ≥ (0 : ℝ), ∀ (C : CubeSystem), C.L = L →
      ∀ (n : ℕ) (ℓ : Label C n) (P : OperationParams)
        (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
        (𝔟 : BoundaryParams C G), 7 ≤ C.R n → ∀ Y₁ Y₂ : Finset (C.pi n ℓ.ord_le).Idx,
      (∀ X ∈ 𝒳, (X ∩ Y₁).Nonempty → X ⊆ Y₁) →
      ∀ (eW : ℕ) (hw : eW ≤ C.eM) (κ : ℝ)
        (E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ),
      E.C₁₉ = C₁₉ → E.θ = θ → E.β ≤ 1 → 2 ≤ θ / 2 * C.M →
      ∀ (F : PairFrame N C.size), F.IsBoundedOn G ((C.pi n ℓ.ord_le).unionSites Y₂) →
      ∀ s₁ : (C.pi n ℓ.ord_le).Idx → ℂ, (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined E
        (ℓ.labelFieldCentre 𝒳 Y₂) s₁ F (Cubes.shrink 1 Y₂) →
      ∀ (V₀ : ComplexData N C.toScales) (ϑ' τ₁ : ℝ), 0 ≤ ϑ' → 0 ≤ τ₁ →
      (∀ c : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom,
        (C.cells c.scale c.2.1).centre ((ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈
          (C.pi n ℓ.ord_le).unionSites Y₂ → ℓ.thirdFieldRows hw 𝒳 V₀ F.pairConfig c ∈ G.lieC ∧
            c.ac * ‖ℓ.thirdFieldRows hw 𝒳 V₀ F.pairConfig c‖ ≤ K𝔳 * ϑ') →
      (ℓ.toDomainSeq.reblock eW hw).DecaysFrom (ℓ.cutSourceNbhd P 𝒳)
        (F.config.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) E.β (θ / 2) τ₁
        ((ℓ.toDomainSeq.reblock eW hw).cubeForce E (ℓ.labelFieldCentre 𝒳 Y₂) s₁ F
          (h𝒳.smoothPairSource 𝔟 hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))) →
      ∀ a : ℝ, 1 ≤ a → a * Real.exp (112 * κ) * (16 * (K𝔳 * ϑ') + τ₁) ≤ E.c₁₂ →
      (ℓ.toDomainSeq.reblock eW hw).IsSmallCubeSource E (ℓ.labelFieldCentre 𝒳 Y₂) s₁ F a
        (h𝒳.smoothPairSource 𝔟 hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))
        (ℓ.thirdFieldRows hw 𝒳 V₀ F.pairConfig) ∧
      ∀ (U : GField G C.size) (α : ℝ) (A : Form1 N C.size), 6 * (C.L : ℝ) ^ 3 * α ≤ 1 →
      F.IsOverOn (ℓ.toDomainSeq.reblock eW hw) U.toConfig α A
        (siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₁) (9 * (C.L ^ 𝔟.eMc * C.L ^ n)) ∩
          siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₁)ᶜ (9 * (C.L ^ 𝔟.eMc * C.L ^ n))) →
      ∀ (e' R' : ℕ) (he' : e' ≤ C.mT)
        (𝔖 : LocalisedSetting (hw.trans C.eM_le_mT) (27 * C.L ^ (C.eM - eW)) he' R'),
      𝔖.D = ℓ.toDomainSeq.reblock eW hw →
      ∀ y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₁) (7 * (C.L ^ 𝔟.eMc * C.L ^ n)),
        y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₁)ᶜ (7 * (C.L ^ 𝔟.eMc * C.L ^ n)) →
        unitNorm U.toConfig (AdF1 F.gauge⁻¹ (h𝒳.thirdField hL 𝔟 Y₂ s₁ E V₀ F))
            (𝔖.D.spacingAt y) y +
          𝔖.unitHolder E.β U.toConfig (AdF1 F.gauge⁻¹ (h𝒳.thirdField hL 𝔟 Y₂ s₁ E V₀ F)) y ≤
          C₃₈ * Real.exp (112 * κ - θ / 2 * C.M) *
            (ϑ' + Real.exp (-(1 / 8 * (θ / 2) * (C.L * C.M * C.R (P.oldOrder n + 1)))) * τ₁) *
              (1 / 4) ^ (n - 𝔖.D.toDomSeq.sc y) := by
  obtain ⟨C₃₈, hC₃₈, h⟩ := exists_thirdField_boundary G hG L hK𝔳 C₁₉ θ hC₁₉
  refine ⟨C₃₈, hC₃₈, fun C hCL n ℓ P 𝒳 h𝒳 hL 𝔟 hR Y₁ Y₂ hY₁ eW hw κ E hE₁₉ hEθ hEβ hθM F hF s₁ hdef
    V₀ ϑ' τ₁ hϑ' hτ hrow h𝔧 a ha hc₁₂ ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := h C hCL n ℓ P 𝒳 h𝒳 hL 𝔟.eMc 𝔟.eMc_add_two_le Y₁ Y₂ _ hY₁ inter_subset_left _ eW
    hw (h𝒳.isSourceRegion_componentInterior hL hw hR le_rfl one_le_two)
    (fun X hX ↦ h𝒳.oldNbhd_three_subset_componentInterior hX one_le_two) κ E hE₁₉ hEθ hEβ hθM F hF
    s₁ hdef _ _ ϑ' τ₁ hϑ' hτ hrow
    (fun _ hc ↦ exists_mem_bondsMeeting_of_thirdFieldRows_ne_zero hc) h𝔧 a ha hc₁₂
  exact ⟨h₁, fun U α A hα hFU e' R' he' 𝔖 h𝔖 ↦
    (h₂ U α A hα hFU F.gauge (fun _ _ _ ↦ rfl) e' R' he' 𝔖 h𝔖).1⟩

/-! ### The trivial pair -/

/-- The source term of the source `0` vanishes, in every frame. -/
theorem DomainSeq.cubeForce_zero {C : CubeSystem} {e R n : ℕ} {he : e ≤ C.mT} [NeZero R]
    {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
    {E : ParameterFamilies D.toSeqDom hG C.eM n κ} (A₀ : Finset (C.pi n hn).Idx)
    (s : (C.pi n hn).Idx → ℂ) (F : PairFrame N C.size) : D.cubeForce E A₀ s F 0 = 0 := by
  have hJ : AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (0 : Form1 N C.size)) = 0 := by
    rw [show Form1.cast D.size_eq_N0 (0 : Form1 N C.size) = 0 from
      map_zero (Form1.castₗ D.size_eq_N0)]
    funext μ x
    simp [AdF1, Ad]
  rw [cubeForce, hJ, ParameterFamilies.force, map_zero, map_zero]
  rfl

omit [NeZero N] in
/-- The form `0` decays from every set, with every number `ρ ≥ 0`. -/
theorem DomainSeq.decaysFrom_zero {C : CubeSystem} {e R : ℕ} {he : e ≤ C.mT} [NeZero R]
    (D : DomainSeq C.toScales e he R) (𝒩 : Finset (Site C.size))
    (U : Config N (SequenceAverages.N0 D.toSeqDom)) (β δ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    D.DecaysFrom 𝒩 U β δ ρ 0 := fun y t _ ↦ by
  refine le_trans ?_ (mul_nonneg hρ (Real.exp_nonneg _))
  have ha := (vectorBlockSpacing_pos D.toSeqDom y.1).le
  unfold yNorm yMod
  refine add_nonpos (add_nonpos ?_ ?_) ?_
  · refine mul_nonpos_of_nonneg_of_nonpos ha (Real.sSup_nonpos ?_)
    rintro _ ⟨i, x, -, rfl⟩
    simp
  · refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (Real.sSup_nonpos ?_)
    rintro _ ⟨i, x, -, rfl⟩
    simp [Dfw, Ad]
  · refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (Real.sSup_nonpos ?_)
    rintro _ ⟨i, x, x', γ, -, -, -, -, -, rfl⟩
    simp [Dfw, Ad]

/-- **The hypotheses of `lem:boundary-field-third` on the fields can be met** (Core
`lem:boundary-field-third`): they hold together at the trivial pair `(1, 0)` with the frame of
transformation `1`, over the gauge field `1`, with the constraint field and the source `0`, for all
numbers `ϑ'` and `Σ` and all parameters which live on the cubes of `Y₂⁻`, if the radii of the
families are positive.  The remaining condition of `exists_thirdField_boundary` asks that the two
numbers be small. -/
theorem Label.AreSmallOld.thirdField_boundary_hypotheses_one {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} (P : OperationParams) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (A₀ Y₂ : Finset (C.pi n ℓ.ord_le).Idx) {eW : ℕ} {hw : eW ≤ C.eM} {κ : ℝ}
    {E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ}
    (hc : 0 < E.ccube) (hE : 0 < E.cE) (hγ : 0 < E.γ) {s₁ : (C.pi n ℓ.ord_le).Idx → ℂ}
    (hs : CubeSystem.IsCubeParameters κ A₀ (Cubes.shrink 1 Y₂) s₁) {r₀ τ α : ℝ} (hr₀ : 0 ≤ r₀)
    (hτ : 0 ≤ τ) (hα : 0 ≤ α) (V : Finset (Site C.size)) :
    (PairFrame.ofPair (1 : Config N C.size) 0).IsBoundedOn G ((C.pi n ℓ.ord_le).unionSites Y₂) ∧
      (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined E A₀ s₁ (.ofPair 1 0)
        (Cubes.shrink 1 Y₂) ∧
      (∀ c : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom,
        (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC ∧
          c.ac * ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ r₀) ∧
      (ℓ.toDomainSeq.reblock eW hw).DecaysFrom (ℓ.cutSourceNbhd P 𝒳)
        ((PairFrame.ofPair (1 : Config N C.size) 0).config.cast
          (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) E.β (E.θ / 2) τ
        ((ℓ.toDomainSeq.reblock eW hw).cubeForce E A₀ s₁ (.ofPair 1 0) 0) ∧
      (PairFrame.ofPair (1 : Config N C.size) 0).IsOverOn (ℓ.toDomainSeq.reblock eW hw)
        (1 : GField G C.size).toConfig α 0 V := by
  refine ⟨.of_gauge_eq_one _ rfl, DomainSeq.isCubeFieldDefined_one _ _ hs hc hE hγ, fun c ↦
    ⟨(G.lieCSubmodule hG).zero_mem, by simpa using hr₀⟩, ?_, ?_⟩
  · rw [DomainSeq.cubeForce_zero]
    exact DomainSeq.decaysFrom_zero _ _ _ _ _ hτ
  · rw [GField.toConfig_one]
    exact PairFrame.isOverOn_one rfl _ hα V

end CoreLean.WilsonLoop
